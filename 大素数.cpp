#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N_WORDS 32

typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

typedef struct {
    uint32_t d[N_WORDS];
} BigInt;

static uint32_t rand32(void) {
    return ((uint32_t)rand() << 16) ^ (uint32_t)rand();
}

void bigint_set_zero(BigInt *a) {
    for (int i = 0; i < N_WORDS; i++) a->d[i] = 0;
}

void bigint_set_one(BigInt *a) {
    bigint_set_zero(a);
    a->d[0] = 1;
}

int bigint_cmp(const BigInt *a, const BigInt *b) {
    for (int i = N_WORDS - 1; i >= 0; i--) {
        if (a->d[i] > b->d[i]) return 1;
        if (a->d[i] < b->d[i]) return -1;
    }
    return 0;
}

void bigint_copy(BigInt *dst, const BigInt *src) {
    for (int i = 0; i < N_WORDS; i++) dst->d[i] = src->d[i];
}

void bigint_sub_one(BigInt *a) {
    int i = 0;
    while (a->d[i] == 0) {
        a->d[i] = (uint32_t)(-1);
        i++;
    }
    a->d[i]--;
}

int bigint_is_even(const BigInt *a) {
    return (a->d[0] & 1) == 0;
}

void bigint_sub(BigInt *res, const BigInt *a, const BigInt *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < N_WORDS; i++) {
        uint64_t ai = a->d[i];
        uint64_t bi = b->d[i] + borrow;
        if (ai < bi) {
            res->d[i] = (uint32_t)(ai + (1ULL << 32) - bi);
            borrow = 1;
        } else {
            res->d[i] = (uint32_t)(ai - bi);
            borrow = 0;
        }
    }
}
void bigint_add_mod(BigInt *res, const BigInt *a, const BigInt *b, const BigInt *mod) {
    uint64_t carry = 0;
    for (int i = 0; i < N_WORDS; i++) {
        uint64_t s = (uint64_t)a->d[i] + b->d[i] + carry;
        res->d[i] = (uint32_t)s;
        carry = s >> 32;
    }
    if (carry || bigint_cmp(res, mod) >= 0) {
        bigint_sub(res, res, mod);
    }
}

void bigint_mul_mod(BigInt *res, const BigInt *a, const BigInt *b, const BigInt *mod) {
    uint64_t prod[2 * N_WORDS];
    memset(prod, 0, sizeof(prod));

    for (int i = 0; i < N_WORDS; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < N_WORDS; j++) {
            uint64_t p = (uint64_t)a->d[i] * b->d[j] + prod[i + j] + carry;
            prod[i + j] = (uint32_t)p;
            carry = p >> 32;
        }
        int k = i + N_WORDS;
        while (carry && k < 2 * N_WORDS) {
            uint64_t s = prod[k] + carry;
            prod[k] = (uint32_t)s;
            carry = s >> 32;
            k++;
        }
    }

    BigInt temp;
    bigint_set_zero(&temp);
    for (int i = 0; i < N_WORDS; i++) {
        temp.d[i] = (uint32_t)prod[i];
    }

    bigint_copy(res, &temp);
    while (bigint_cmp(res, mod) >= 0) {
        bigint_sub(res, res, mod);
    }
}

void bigint_pow_mod(BigInt *res, const BigInt *base, const BigInt *exp, const BigInt *mod) {
    BigInt result, b;
    bigint_set_one(&result);
    bigint_copy(&b, base);

    for (int i = 0; i < N_WORDS; i++) {
        uint32_t word = exp->d[i];
        for (int j = 0; j < 32; j++) {
            if (word & (1U << j)) {
                bigint_mul_mod(&result, &result, &b, mod);
            }
            bigint_mul_mod(&b, &b, mod, mod);
        }
    }
    bigint_copy(res, &result);
}

int trial_division(const BigInt *n) {
    static uint32_t primes[] = {
        2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
        59,61,67,71,73,79,83,89,97,101,103,107,109,113
    };
    for (int pi = 0; pi < 30; pi++) {
        uint32_t p = primes[pi];
        uint64_t rem = 0;
        for (int i = N_WORDS - 1; i >= 0; i--) {
            rem = ((rem << 32) | n->d[i]) % p;
        }
        if (rem == 0) {
            if (n->d[0] == p) {
                int all_zero = 1;
                for (int i = 1; i < N_WORDS; i++) {
                    if (n->d[i] != 0) { all_zero = 0; break; }
                }
                if (all_zero) return 1;
            }
            return 0;
        }
    }
    return 1;
}

int miller_rabin_simple(const BigInt *n) {
    BigInt one_val;
    bigint_set_one(&one_val);
    if (bigint_cmp(n, &one_val) <= 0) return 0;
    if (n->d[0] == 2 && n->d[1] == 0) return 1;
    if (bigint_is_even(n)) return 0;

	BigInt d;
	bigint_copy(&d, n);
	bigint_sub_one(&d);
	int s = 0;
	
	while (bigint_is_even(&d)) {
    	uint32_t carry = 0;
    	for (int i = 0; i < N_WORDS; i++) {
    	    uint32_t current = d.d[i];
    	    d.d[i] = (current >> 1) | (carry << 31);
    	    carry = current & 1;
    	}
    	s++;
	}
	
    static uint32_t bases[] = {2, 3, 5, 7, 11, 13, 17};
    BigInt a, x, n_minus_1, one;
    bigint_set_one(&one);
    bigint_copy(&n_minus_1, n);
    bigint_sub_one(&n_minus_1);

    for (int bi = 0; bi < 7; bi++) {
        uint32_t base_val = bases[bi];
        if (base_val >= 0xFFFFFFFF) continue;

        bigint_set_zero(&a);
        a.d[0] = base_val;
        if (bigint_cmp(&a, n) >= 0) continue;

        bigint_pow_mod(&x, &a, &d, n);

        if (bigint_cmp(&x, &one) == 0) continue;
        if (bigint_cmp(&x, &n_minus_1) == 0) continue;

        int composite = 1;
        for (int r = 1; r < s; r++) {
            bigint_mul_mod(&x, &x, &x, n);
            if (bigint_cmp(&x, &n_minus_1) == 0) {
                composite = 0;
                break;
            }
        }
        if (composite) return 0;
    }
    return 1;
}

int main() {
    srand((unsigned int)time(NULL));
    
    printf("\nGenerating a new 1024-bit probable prime...\n");

    int attempts = 0;
    clock_t start = clock();

    while (1) {
        attempts++;
        BigInt candidate;
        for (int i = 0; i < N_WORDS; i++) {
            candidate.d[i] = rand32();
        }
        candidate.d[N_WORDS - 1] |= 0x80000000U;
        candidate.d[0] |= 1; 

        if (!trial_division(&candidate)) continue;

        if (miller_rabin_simple(&candidate)) {
            double elapsed = ((double)(clock() - start)) / CLOCKS_PER_SEC;
            printf("\n*** SUCCESS ***\n");
            printf("Attempts: %d, Time: %.1f seconds\n", attempts, elapsed);
            printf("Prime (hex):\n");
            for (int i = N_WORDS - 1; i >= 0; i--) {
                printf("%08x", (unsigned int)candidate.d[i]);
                if (i % 4 == 0) printf("\n");
            }
            break;
        }

        if (attempts % 2000 == 0) {
            double elapsed = ((double)(clock() - start)) / CLOCKS_PER_SEC;
            printf("Attempt %d, time: %.1f s\n", attempts, elapsed);
        }

        if (attempts > 200000) {
            printf("Too many attempts. Exiting.\n");
            break;
        }
    }

    return 0;
}

#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct
{
    unsigned int digit[80];
    int length;
} BigInt;
BigInt big_zero = {{0}, 1};
BigInt big_one = {{1}, 1};
BigInt big_two = {{2}, 1};
BigInt big_three = {{3}, 1};
BigInt big_four = {{4}, 1};
int getEffectiveLength(BigInt num);
int is_greater(BigInt x, BigInt y);
int is_equal(BigInt x, BigInt y);
BigInt left_shift(BigInt x, int y);
BigInt right_shift(BigInt x, int y);
BigInt binary_add(BigInt x, BigInt y);
BigInt binary_sub(BigInt x, BigInt y);
BigInt binary_mult(BigInt x, BigInt y);
BigInt binary_mod(BigInt x, BigInt y);
int get_bit(BigInt num, int pos);
void randomBigNum(BigInt *num, int bitLength);
int small_prime_test(BigInt n);
int is_probably_prime(BigInt n);
void generate_big_prime();
void print_hex(BigInt num);

int getEffectiveLength(BigInt num) 
{
    for (int i = 79; i >= 0; i--) {
        if (num.digit[i] != 0) return i + 1;
    }
    return 1;
}

int is_greater(BigInt x, BigInt y)
{
    if (x.length != y.length) return x.length > y.length;
    for (int i = x.length - 1; i >= 0; i--) {
        if (x.digit[i] > y.digit[i]) return 1;
        if (x.digit[i] < y.digit[i]) return 0;
    } 
    return 0;
}

int is_equal(BigInt x, BigInt y)
{
    if (x.length != y.length) return 0;
    for (int i = 0; i < x.length; i++) {
        if (x.digit[i] != y.digit[i]) return 0;
    }
    return 1;
}

BigInt left_shift(BigInt num, int shift) 
{
    if (shift == 0) return num;
    
    BigInt result = big_zero;
    int word_shift = shift / 32;
    int bit_shift = shift % 32;
    
    for (int i = 0; i < num.length; i++) {
        int target_idx = i + word_shift;
        if (target_idx >= 80) break;
        
        result.digit[target_idx] |= num.digit[i] << bit_shift;
        
        if (bit_shift > 0 && target_idx + 1 < 80) {
            result.digit[target_idx + 1] |= num.digit[i] >> (32 - bit_shift);
        }
    }
    
    result.length = getEffectiveLength(result);
    return result;
}

BigInt right_shift(BigInt num, int shift) 
{
    if (shift == 0) return num;
    
    BigInt result = big_zero;
    int word_shift = shift / 32;
    int bit_shift = shift % 32;
    
    if (word_shift >= num.length) return big_zero;
    
    for (int i = word_shift; i < num.length; i++) {
        int target_idx = i - word_shift;
        if (target_idx >= 80) break;
        
        result.digit[target_idx] |= num.digit[i] >> bit_shift;
        
        if (bit_shift > 0 && i + 1 < num.length && target_idx < 79) {
            result.digit[target_idx] |= num.digit[i + 1] << (32 - bit_shift);
        }
    }
    
    result.length = getEffectiveLength(result);
    return result;
}

BigInt binary_add(BigInt x, BigInt y)
{
    BigInt res = big_zero;
    unsigned long long carry = 0;
    int max_len = (x.length > y.length) ? x.length : y.length;
    
    for (int i = 0; i < max_len; i++) {
        unsigned long long sum = carry;
        if (i < x.length) sum += x.digit[i];
        if (i < y.length) sum += y.digit[i];
        res.digit[i] = (unsigned int)(sum & 0xFFFFFFFF);
        carry = sum >> 32;
    }
    
    if (carry > 0 && max_len < 80) {
        res.digit[max_len] = (unsigned int)carry;
        res.length = max_len + 1;
    } else {
        res.length = max_len;
    }
    
    return res;
}

BigInt binary_sub(BigInt x, BigInt y)
{
    if (!is_greater(x, y) && !is_equal(x, y)) {
        return big_zero;
    }
    
    BigInt res = big_zero;
    long long borrow = 0;
    
    for (int i = 0; i < x.length; i++) {
        long long x_val = x.digit[i];
        long long y_val = (i < y.length) ? y.digit[i] : 0;
        long long diff = x_val - y_val - borrow;
        
        if (diff < 0) {
            diff += (1LL << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        
        res.digit[i] = (unsigned int)diff;
    }
    
    res.length = getEffectiveLength(res);
    return res;
}

BigInt binary_mult(BigInt x, BigInt y)
{
    BigInt res = big_zero;
    
    for (int i = 0; i < x.length; i++) {
        unsigned long long carry = 0;
        for (int j = 0; j < y.length; j++) {
            if (i + j >= 80) continue;
            
            unsigned long long product = (unsigned long long)x.digit[i] * y.digit[j];
            unsigned long long sum = product + res.digit[i + j] + carry;
            res.digit[i + j] = (unsigned int)(sum & 0xFFFFFFFF);
            carry = sum >> 32;
        }
        
        int pos = i + y.length;
        while (carry > 0 && pos < 80) {
            unsigned long long sum = (unsigned long long)res.digit[pos] + carry;
            res.digit[pos] = (unsigned int)(sum & 0xFFFFFFFF);
            carry = sum >> 32;
            pos++;
        }
    }
    
    res.length = getEffectiveLength(res);
    return res;
}

BigInt binary_mod_fast(BigInt x, unsigned int small_y)
{
    if (small_y == 0) return big_zero;
    
    unsigned long long remainder = 0;
    
    for (int i = x.length - 1; i >= 0; i--) {
        remainder = (remainder << 32) | x.digit[i];
        remainder %= small_y;
    }
    
    BigInt result = big_zero;
    result.digit[0] = (unsigned int)remainder;
    result.length = 1;
    return result;
}

BigInt binary_mod(BigInt x, BigInt y)
{
    if (is_equal(y, big_zero)) return big_zero;
    if (is_equal(x, y)) return big_zero;
    if (!is_greater(x, y)) return x;
    if (y.length == 1) {
        return binary_mod_fast(x, y.digit[0]);
    }
    
    BigInt remainder = x;
    BigInt divisor = y;
    
    while (is_greater(remainder, divisor) || is_equal(remainder, divisor)) {
        int shift = 0;
        BigInt temp = divisor;
        
        while (is_greater(remainder, temp) && shift < 1024) {
            temp = left_shift(temp, 1);
            shift++;
        }
        
        if (is_greater(temp, remainder)) {
            shift--;
            temp = right_shift(temp, 1);
        }
        
        if (shift <= 0) {
            remainder = binary_sub(remainder, divisor);
        } else {
            remainder = binary_sub(remainder, temp);
        }
        
        if (is_equal(remainder, big_zero)) break;
    }
    
    remainder.length = getEffectiveLength(remainder);
    return remainder;
}

int get_bit(BigInt num, int pos) {
    int word_index = pos / 32;
    int bit_index = pos % 32;
    
    if (word_index >= num.length || word_index >= 80) {
        return 0;
    }
    
    return (num.digit[word_index] >> bit_index) & 1;
}

void factor_n_minus_1(BigInt n, int *k, BigInt *q) {
    BigInt n_minus_1 = binary_sub(n, big_one);
    *k = 0;
    *q = n_minus_1;
    
    while ((q->digit[0] & 1) == 0) {
        *q = right_shift(*q, 1);
        (*k)++;
    }
}

BigInt modular_power(BigInt base, BigInt exponent, BigInt modulus) {
    BigInt result = big_one;
    BigInt temp_base = base;
    
    for (int i = 0; i < exponent.length * 32; i++) {
        if (get_bit(exponent, i)) {
            result = binary_mult(result, temp_base);
            result = binary_mod(result, modulus);
        }
        temp_base = binary_mult(temp_base, temp_base);
        temp_base = binary_mod(temp_base, modulus);
    }
    
    return result;
}

int primality_test(BigInt n, BigInt test_base) {
    if (is_equal(test_base, n)) return 1;
    
    if (is_equal(binary_mod(n, test_base), big_zero)) {
        return 0;
    }
    
    int k;
    BigInt q;
    factor_n_minus_1(n, &k, &q);
    
    BigInt n_minus_1 = binary_sub(n, big_one);
    
    BigInt current = modular_power(test_base, q, n);
    
    if (is_equal(current, big_one) || is_equal(current, n_minus_1)) {
        return 1;
    }
    
    for (int i = 1; i < k; i++) {
        current = binary_mult(current, current);
        current = binary_mod(current, n);
        
        if (is_equal(current, n_minus_1)) {
            return 1;
        }
    }
    
    return 0;
}

void randomBigNum(BigInt *num, int bitLength) {
    int arrayLength = (bitLength + 31) / 32;
    
    *num = big_zero;
    
    for (int i = 0; i < arrayLength; i++) {
        num->digit[i] = (unsigned int)rand();
        if (i < arrayLength - 1) {
            num->digit[i] ^= ((unsigned int)rand() << 16);
        }
    }
    
    if (arrayLength > 0) {
        int bits_in_last = bitLength % 32;
        if (bits_in_last == 0) bits_in_last = 32;
        unsigned int mask = (1u << (bits_in_last - 1)) - 1;
        num->digit[arrayLength - 1] &= mask;
        num->digit[arrayLength - 1] |= (1u << (bits_in_last - 1));
    }
    
    num->digit[0] |= 1;
    
    num->length = getEffectiveLength(*num);
}

int small_prime_test(BigInt n) {
    unsigned int small_primes[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
        31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97
    };
    
    int prime_count = sizeof(small_primes) / sizeof(small_primes[0]);
    
    for (int i = 0; i < prime_count; i++) {
        if (n.length == 1 && n.digit[0] == small_primes[i]) return 1;
        
        unsigned long long remainder = 0;
        for (int j = n.length - 1; j >= 0; j--) {
            remainder = (remainder << 32) | n.digit[j];
            remainder %= small_primes[i];
        }
        
        if (remainder == 0) {
            return 0;
        }
    }
    
    return 1;
}

BigInt generate_random_base(BigInt n) {
    BigInt a;
    BigInt n_minus_3 = binary_sub(n, big_three);
    
    do {
        randomBigNum(&a, 512);
        
        a = binary_mod(a, n_minus_3);
        a = binary_add(a, big_two);
        
    } while (is_greater(a, n) || is_equal(a, big_zero) || is_equal(a, big_one));
    
    return a;
}

int is_probably_prime(BigInt n) {
    if (is_equal(n, big_one)) return 0;
    if (is_equal(n, big_two) || is_equal(n, big_three)) return 1;
    
    if (!small_prime_test(n)) {
        return 0;
    }
    
    for (int i = 0; i < 5; i++) {
        BigInt a = generate_random_base(n);
        if (!primality_test(n, a)) {
            return 0;
        }
    }
    
    return 1;
}

void print_hex(BigInt num) {
    for (int i = num.length - 1; i >= 0; i--) {
        printf("%08X", num.digit[i]);
    }
    printf("\n");
}

void generate_big_prime() {
    printf("开始生成128位大素数...\n");
    int attempts = 0;
    clock_t start = clock();
    
    BigInt candidate;
    
    do {
        attempts++;
        if (attempts % 100 == 0) {
            printf("已尝试%d次\n", attempts);
        }
        
        randomBigNum(&candidate, 128);
        
        candidate.digit[0] |= 1;
        candidate.length = getEffectiveLength(candidate);
        
        if (!small_prime_test(candidate)) continue;
        
        if (is_probably_prime(candidate)) {
            double time_used = (double)(clock() - start) / CLOCKS_PER_SEC;
            
            printf("\n***找到素数！***\n");
            printf("尝试次数：%d\n", attempts);
            printf("总用时：%.2f秒\n", time_used);
            printf("素数：");
            print_hex(candidate);
            
            break;
        }
        
        if ((double)(clock() - start) / CLOCKS_PER_SEC > 120) {
            printf("超时！2分钟内未找到素数\n");
            break;
        }
        
    } while (1);
}

int main() {
    srand((unsigned int)time(NULL));
    generate_big_prime();
    return 0;
}

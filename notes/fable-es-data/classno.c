// classno.c -- class numbers h(-4kp) (primitive reduced forms of discriminant -4kp) for the primes p read from stdin.
//   classno k1 k2 ... < primes.txt      output: p  h(-4 k1 p)  h(-4 k2 p) ...
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll gcdll(ll a, ll b) { while (b) { ll t = a % b; a = b; b = t; } return a < 0 ? -a : a; }
static ll h(ll D) {            // D < 0, D = 0 or 1 mod 4
    ll n = 0;
    for (ll a = 1; 3 * a * a <= -D; a++)
        for (ll b = -a + 1; b <= a; b++) {
            if ((b - D) & 1) continue;                       // b = D mod 2
            ll t = b * b - D; if (t % (4 * a)) continue;
            ll c = t / (4 * a); if (c < a) continue;
            if ((a == c) && b < 0) continue;
            if (gcdll(gcdll(a, b), c) != 1) continue;
            n++;
        }
    return n;
}
int main(int argc, char **argv) {
    ll p;
    while (scanf("%lld", &p) == 1) { printf("%lld", p); for (int i = 1; i < argc; i++) printf("\t%lld", h(-4 * atoll(argv[i]) * p)); printf("\n"); }
    return 0;
}

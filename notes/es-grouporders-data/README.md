# Brief 124 data and scripts

Regenerate (2 cores, about 10 minutes in all):

    gcc -O3 -march=native -o charts charts.c -lm; gcc -O3 -o phi6 phi6.c; gcc -O2 -o qf qf.c; gcc -O3 -o echarts echarts.c
    ./charts range 1000 1000000000 3 > /tmp/ch1e9.txt          # hard primes + every 3rd control prime (~4 min)
    awk '{print $1}' /tmp/ch1e9.txt | ./phi6 > /tmp/phi6.txt
    python3 analyse.py; python3 refine.py; python3 baseline.py; python3 compare.py     # see each file's header
    python3 verify.py; python3 cyclo_check.py                                          # §1 checks
    ./qf 14000000 < hard-1e6-1e7.txt > /tmp/qf67.txt; python3 qf_analyse.py           # §4 (list via awk on ch1e9)

Outputs kept: summary-1e9.txt, refine-1e9.txt, baseline-1e9.txt, compare-1e9.txt, extremes-summary.txt, checks.txt,
qf-summary.txt, lift-*.txt, union-failures-hard-1e9.txt (the 482 hard p < 1e9 where every chart m = 1..12 fails),
charts-extremes.txt.gz, qf-*.txt.gz. Output format of charts: `p hard mask rmask` (bit m-1 of mask = chart m fires;
rmask has 4 bits per m: IIlin, Ilin, IIquad, Idir).

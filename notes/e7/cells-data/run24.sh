#!/bin/sh
# the 24 unsettled n in (105,411,381,075, 2e11] of the Fable report, Theorem D_3 with enlargements and symmetry, 40 s each
for n in "$@"; do ./cells $n 3 -sym -enl -tlimit 40 -quiet -emit runs/u/c_$n.txt | tail -1; done

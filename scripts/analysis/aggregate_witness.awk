# Streams least_witness output; per decade d = floor(log10 p): histograms of
# P = min(PII,PI) (least ab), e = min(eII,eI), Mmin, n2; keeps extreme lines.
BEGIN{FS=OFS="\t"}
NR==1{next}
{ p=$1; d=int(log(p)/log(10)+1e-9); P=($7<$8)?$7:$8; e=($5<$6)?$5:$6;
  cnt[d]++; hP[d","P]++; he[d","e]++; hn[d","$2]++;
  b=int(log($9)/log(2)); hM[d","b]++;
  if(P>maxP[d]){maxP[d]=P; argP[d]=$0} if(e>maxE[d]){maxE[d]=e; argE[d]=$0}
  if($9>maxM[d]){maxM[d]=$9; argM[d]=$0}
  if(P>=1500||e>=39||$9>=20000||$2>=67) print "X", $0 > XF }
END{ for(k in hP) print "P",k,hP[k] > HF; for(k in he) print "E",k,he[k] > HF;
  for(k in hn) print "N",k,hn[k] > HF; for(k in hM) print "M2",k,hM[k] > HF;
  for(d in cnt) print "C",d,cnt[d] > HF }

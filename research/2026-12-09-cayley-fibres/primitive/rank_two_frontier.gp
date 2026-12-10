\\ Exact rational mark and second-descent upper bound at the reciprocal sections.
{
my(n=369720001, e=ellinit([-n^2,0]), p=[466603201,6148726378080]);
if(!ellisoncurve(e,p) || ellorder(e,p)!=0, error("known nontorsion point"));
my(r=ellrank(e,0,[p]), t=elltors(e)[2]);
if(t!=[2,2] || r[2]!=2 || r[3]!=2, error("descent bounds changed"));
print("n = ",n,", E[2] dimension = 2, known nontorsion point = ",p);
print("Cassels rank = ",r[3],", descent upper bound = ",r[2],", Selmer dimension = ",r[2]+r[3]+2);
print("2-infinity Selmer corank = 2 by the proof in pari_rank_bounds.md");
}
quit

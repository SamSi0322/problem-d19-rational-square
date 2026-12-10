{
my(f=[8714304*x^2-35241914736*x+35629542741997,
      8714304*x^2-36067977370225,2904768*x^2+11747304912*x-36504656764741]);
my(R=gcd([polresultant(f[1],f[2]),polresultant(f[1],f[3]),polresultant(f[2],f[3])]));
if(R!=2^22*3^10*41^6*103^2*487^2,error("resultants"));
if(kronecker(1085,103)!=1 || kronecker(1085,487)!=1,error("nonsplit character"));
if(factor(1085)[,1]!=[5,7,31]~,error("quaternion support"));
print("resultant gcd = 2^22 * 3^10 * 41^6 * 103^2 * 487^2");
print("1085 = 5 * 7 * 31 and is a quadratic residue at 103 and 487");
}
quit

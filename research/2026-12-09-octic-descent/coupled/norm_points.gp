{
  nbase=3458321;
  for(j=1,4,
    t=[44/5,212/5,340/11,500/11][j];F=t^4-6*t^2+1; q=F/nbase;
    v=qfsolve(matdiagonal([denominator(q),-21*denominator(q),-numerator(q)]));
    if(type(v)!="t_COL" || v[3]==0,error("no conic witness"));
    x=v[1]/v[3]; y=v[2]/v[3];
    if(x^2-21*y^2!=q,error("norm identity"));
    n=core(numerator(F)*denominator(F));E=ellinit([-n^2,0]); bounds=ellrank(E)[1..2];
    print("s=",t," n=",n," norm witness=",x,",",y," algebraic rank bounds=",bounds);
  )
}
quit

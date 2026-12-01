for(i=1,8,my(n=[5,7,17,31,41,73,79,89][i],D=n^2-4,E=ellinit([0,2*(3*n^2-4),0,D^2,0]));my(r=ellrank(E),t=elltors(E));if(r[2]!=0 || t[1]!=4 || !ellisoncurve(E,[-D,2*n*D]),error("opposite A"));print(n," rank ",r[1..2]," torsion ",t[2]))
nf=nfinit(x^2+1); pr=idealprimedec(nf,2)[1]; i=Mod(x,x^2+1);
for(k=1,2,X=if(k==1,-(1+i)/4,-1/4);print("K2 witness ",X," squares ",nfislocalpower(nf,pr,X^2+1,2),",",nfislocalpower(nf,pr,(X-1)^2+1,2)," norm ",norm(X/(X-1))," Hilbert ",hilbert(2,norm(X/(X-1)),2)))
t=3;f=x*(1-4*t^2*x)*(x^2-(4+2*t^2)*x+(2-t^2)^2);E=ellinit(ellfromeqn(y^2-f));if(ellrank(E)[2]!=0 || elltors(E)[1]!=2,error("t=3 Jacobian"));
for(k=1,3,z=[0,1/(2*t),-1/(2*t)][k];u=(2-(z-t)^2)*(2*t*z-1)/(z^2+t^2-1);v=(2-(-z-t)^2)*(-2*t*z-1)/(z^2+t^2-1);if(issquare(u)&&issquare(v),error("unexpected fibre"));print("t=3 z=",z," square tests ",u,",",v))

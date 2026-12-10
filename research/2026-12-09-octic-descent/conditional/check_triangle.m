K<i> := QuadraticField(-1);
E := EllipticCurve([K|0,-1-i,0,i,0]);
assert jInvariant(E) eq 128 and Norm(Conductor(E)) eq 512;
for row in [[5,2],[13,5]] do
    p := row[1]; a := GF(p)!row[2];
    Ep := EllipticCurve([GF(p)|0,-1-a,0,a,0]);
    Eb := EllipticCurve([GF(p)|0,-1+a,0,-a,0]);
    assert TraceOfFrobenius(Ep) eq -2 and TraceOfFrobenius(Eb) eq 2;
end for;
R<z> := PolynomialRing(K);
f := z*(z-1)*(z-i);
g := z*(z-1)*(z+i);
assert Evaluate(g,-i*z) eq i*f;
assert Evaluate(f,1+i) eq i-1;
assert not IsSquare(K!i);
print "j=128; conductor norm 512; both Frobenius trace pairs (-2,2)";
print "Conjugation and omitted-abscissa identities verified";
quit;

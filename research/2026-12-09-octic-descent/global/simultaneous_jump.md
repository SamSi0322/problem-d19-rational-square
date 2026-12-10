# Simultaneous rank jumps at a mixed rational marked point

The pair of rank conditions in ../reflection/rank_jump.md holds simultaneously for distinct trace parameters on a single genuine mixed marked coset. Explicitly, take n=161, u=8, v=15, ρ=17. On E_n put B=(529i,8993(i−1)), V=(−63,1176), and W=B+V+[i]V. Both rational directions in the marked shift are used. For its two traces one obtains

    M = (474721/961, −309223200/29791),
    N = (3683154721/5612161, −216696376445760/13295209409).

For (x,y) on the marked trace, put m=√((x−n)/2)/(√x+√((x+n)/2)), taking the positive square roots. The two parameters here are 8/25 and 80/233. Their rational reflection Jacobians y²=x(x+161)(x+161m²) have exact ranks two and one, respectively. Positive rank alone follows already from the displayed points in the certificate output: each has nonzero ordinate and the full torsion is (Z/2)² by the uniform torsion theorem or by exact computation. The missing rational scale at W satisfies

    Norm(x(W)/161−i)/2 = 29 (1360/6329)².

Thus simultaneous positive ranks occur even at distinct parameters and in a genuinely mixed direction. Any contradiction involving these two rank jumps must use further information about the points that lift and share a physical scale. This example makes no claim about other shifts for n=161.

Run PARI/GP on simultaneous_jump.gp and compare with simultaneous_jump.out.

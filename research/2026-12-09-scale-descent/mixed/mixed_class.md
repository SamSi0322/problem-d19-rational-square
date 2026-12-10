# An everywhere locally soluble doubled mixed-translation class at kernel 50161

Let K=Q(i) and E have equation y²=x³−n²x with n=50161=103·487. Write [i](x,y)=(−x,iy). Take a=29767, b=23863, s²=(a²+b²)/2, m²=ab/n, with s,m positive, and set

    B=(nia/b, n²(1−i)sm/b²),
    P=(727758529/14161,4270884257520/1685159),
    Q=(1646270877797503/6553388209,65451054046957156597368/530516435683177),
    W=B−3P−3Q+[i](P+3Q).

These are group operations on E. For U∈E(K) put t_U=x(U)/n and F(U)=N(t_U−i)/2. The three rational-ratio tests mean that N(t_U), N(t_U−1)/2 and N(t_U+1)/2 are positive rational squares. They hold exactly at W as verified by common_local.gp. All three classes persist after addition of a rational point or of [i] times a rational point by the ordinary full two-descent characters and the Gaussian norm. Moreover B is a marked ratio seed in the unique v24 target coset (changing the sign of the standard ordinate changes B by a double). Thus W is a mixed candidate in this coset. The real number F(W) is positive, and it is square in Q_p for p∈{2,3,5,7,11,13,17,37,41,103,487}. The certificate gives valuations and unit residues with modulus 8 at 2 and modulus p otherwise. Its least obstructing prime is 23, at which the residue is 15.

Together with the companion split and inert good-prime coset coverage, the surface with mixed elliptic parameters R,S given by

    c²=F(W+[2]R+[2i]S)

has a nonboundary point over every Q_v. At the listed places take R=S=O. At the other finite places use the good-prime coset assertions, which give nonboundary lifts in exactly this reduced mixed translation class. At the real place take R=S=O. This proves survival of one global doubled class for the full family of local tests, allowing R and S to range over the local elliptic groups independently at each place. It does not assert weak approximation inside the global Mordell–Weil group, the existence of a single rational pair satisfying all tests, or the absence of a finer descent.

Run `gp -fq common_local.gp` and compare the exact output to common_local.out.

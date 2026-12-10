# Opposite pairs on the rational-distance surface

The proofs in confocal.md give the two diagonal Gaussian-label constraints modulo 16, a simultaneous marked rank-jump construction and the everywhere locally soluble genus-five fibers at t=23/16 and 47/33 that nonetheless have no rational points. The proof in confocal_rank.md gives the additional rank obstruction for the elliptic curve W_t including the two-character rank bound and circumstances forcing rank at least three. All t in these notes are signed sums of opposite distances, except where the positive sum is specified explicitly. None of these results excludes every admissible configuration.

The commands below use Python 3 with SymPy and PARI/GP with the working directory set to the directory containing this file.

    python3 confocal_local.py
    python3 confocal_sieve.py
    gp -fq confocal_witness.gp
    gp -fq confocal_sieve.gp
    gp -fq confocal_rank.gp

Compare stdout with confocal_local.out, confocal_sieve.out, confocal_witness.out, confocal_sieve_gp.out and confocal_rank.out respectively. Stderr should be empty. The two sieve implementations are independent. Both enumerate all directions in the signed confocal chart over F_89 including infinity. All published rank upper bounds are algebraic descent bounds. The rank assertions giving positive rank provide rational infinite-order witnesses or a direct group-theoretic proof.

The older elliptic quotient and the Gaussian labels use v24 Paper 1, sections 2 and 6. The finite-index subgroup calculation uses Gušić and Tadić, “Injectivity of the specialization homomorphism of elliptic curves,” Theorem 1.1, https://arxiv.org/abs/1409.7189 .

The independent positive construction in inert_cosets.md places a rank-four lattice of Gaussian elliptic points on each of five all-inert kernels. All distance ratios are rational there. Run `gp -fq inert_cosets.gp` and compare stdout with inert_cosets.out for the certified rank, mod-two independence, four ratio and scale tests, and the exact nonsquare scale at the nondegenerate point on kernel 161.

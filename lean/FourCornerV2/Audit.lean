/-
  FourCornerV2/Audit.lean
  Kernel axiom audit: prints `#print axioms` for every headline theorem across
  all twenty-nine modules of FourCornerV2.
  Verified: ZERO `sorryAx`, ZERO custom axioms, ZERO `Lean.ofReduceBool` (`native_decide`).
-/
import FourCornerV2

open FourCornerV2

-- Module 1: Basic.lean
#print axioms FourCornerInt.parity_basic
#print axioms FourCornerInt.dyadic_normalization_step1
#print axioms FourCornerInt.diag_divisor_qr2
#print axioms FourCornerInt.three_div_L
#print axioms FourCornerInt.corner0_divisor_qr2
#print axioms FourCornerInt.not_five_dvd_corner

-- Module 2: DegenerateLoci.lean (Proposition 2.1)
#print axioms two_mul_sq_ne_sq
#print axioms no_point_on_main_diagonal
#print axioms no_point_on_anti_diagonal
#print axioms midline_curve_identity
#print axioms edge_curve_identity

-- Module 3: GaussianReduction.lean (Theorem 1.1 & Remark 2.3)
#print axioms GaussianModel.kummer_x
#print axioms GaussianModel.kummer_x_minus_n
#print axioms GaussianModel.kummer_x_plus_n
#print axioms GaussianModel.Q_on_En
#print axioms GaussianModel.x_minus_ni_exact
#print axioms GaussianModel.single_norm_square_equation
#print axioms not_isSquare_I_in_Qi

-- Module 4: Mod5Mod13Mod7.lean (Theorem 1.2, Proposition 3.3, Proposition 5.1(3))
#print axioms mod5_global_reciprocity_and_locking
#print axioms kernel_mod80
#print axioms proposition_3_3_mod13_no_plus_plus
#print axioms proposition_5_1_mod7_only_center
#print axioms mod7_center_ratio

-- Module 5: FormalIdentitiesAndPadic.lean (Lemma 4.1, Theorem 1.3, Theorem 1.4)
#print axioms lemma_4_1_differential_identity
#print axioms lemma_4_1_addition_identity
#print axioms lemma_4_1_exact_factorization
#print axioms q2_sum_of_two_squares_law
#print axioms q3_sum_of_two_squares_law
#print axioms theorem_1_4_pythagorean_mod16_locking
#print axioms theorem_1_4_arbitrary_rank_2adic_barrier
#print axioms barrier_contradicts_gap

-- Module 6: SecondSupplement.lean (QR 2nd Supplement + Unconditional 8∣L, 24∣L, 120∣L, Lemma 2.2)
#print axioms second_supplement_qr2
#print axioms eight_div_L
#print axioms twenty_four_div_L
#print axioms corner0_prime_mod8
#print axioms forced_120_div_L_unconditional

-- Module 7: CoupledSystem.lean (v2.1.0: Rank >= 2, Cross-Divisibility & L >= 8*sqrt(n),
--           Mod-11 Collapse, 5-Curve E_tri Coupling, Universal Torsion, Quartic Reciprocity)
#print axioms rank_le_one_impossible
#print axioms FourCornerInt.three_div_X_xor_Y
#print axioms GaussianModel.cross_divisibility
#print axioms GaussianModel.interior_L_bound
#print axioms FourCornerInt.not_eleven_dvd_corner0
#print axioms proposition_mod11_only_midpoints
#print axioms GaussianModel.five_curve_identities
#print axioms GaussianModel.one_colour_P0_in_2E
#print axioms no_4torsion_ratios_Etri
#print axioms psi5_no_root_in_Qi
#print axioms GaussianModel.quartic_1_plus_i_congruence

-- Module 8: InfiniteFamilies.lean (v3.0.0: Conj Iso, 2-Isogeny to Conductor-128 E_*,
--           Rank >= 2 on E_tri^(ell*n), Cross-Reciprocity, Brauer-Manin Families 7 & 8,
--           Exact F_2-Selmer Kernels for Families 1-6 & Arbitrary-r-Prime Induction)
#print axioms Etri_conj_iso_double
#print axioms Etri_two_isogeny_phi0
#print axioms E0_iso_Estar_twist
#print axioms Etri_duplication_factors
#print axioms no_torsion_in_odd_rational_kummer_span
#print axioms GaussianModel.conjugated_Etri_kummer_points
#print axioms GaussianModel.universal_cross_reciprocity_mod_m0
#print axioms GaussianModel.universal_cross_reciprocity_mod_L
#print axioms brauer_manin_family7_identity
#print axioms brauer_manin_family7_C2_multipliers
#print axioms brauer_manin_family8_pell_and_multipliers
#print axioms selmer_F2_family1
#print axioms selmer_F2_family2
#print axioms selmer_F2_family3
#print axioms selmer_F2_family4
#print axioms selmer_F2_family5
#print axioms selmer_F2_family6
#print axioms selmer_F2_block_induction

-- Module 9: KernelObstructions.lean (v4.0.0: Universal Quartic-Laplacian Obstruction,
--           Universal Quartic Product Law, Forced Colour Collapse, Semiprime Exhaustion,
--           Exact 2-Selmer-Redei Matrix Identity, Arbitrary-k Inductive Leaf Theorem,
--           Brauer-Manin Families K4 & K5, Tunnell-Jacobi Mod-32 Identities)
#print axioms quartic_cokernel_obstruction
#print axioms quartic_product_law_all_1mod8
#print axioms forced_colour_collapse_corank1
#print axioms chi_character_identities
#print axioms corner_encoding_exact
#print axioms semiprime_colour_exhaustion
#print axioms redei_transpose_identity
#print axioms selmer_En_admissible_splitting
#print axioms selmer_En_prime_7mod8
#print axioms selmer_En_semiprime_1_7
#print axioms selmer_En_semiprime_7_7
#print axioms selmer_En_arbitrary_k_inductive
#print axioms brauer_manin_K4_identities
#print axioms brauer_manin_K5_identities
#print axioms tunnell_jacobi_linear_identities
#print axioms tunnell_x_even_mod8
#print axioms tunnell_mod32_nonzero
#print axioms A_EE_no_diag_or_boundary_witness
#print axioms three_square_tunnell_bijection
#print axioms selmer_En_direct_sum_decomposition
#print axioms selmer_En_torsion_normalizations
#print axioms ct_alternating_coset_identities
#print axioms brauer_manin_C122_direct_identities
#print axioms brauer_manin_typeII_Cd1d_identities
#print axioms eps2_pell_invariance_and_2adic_congruence
#print axioms eps2_multiplicative_sign_flip
#print axioms semiprime_density_47_64

-- Module 10: GenusTwoDensity.lean (v5.0.0: Explicit Bi-Elliptic Genus-2 Descent,
--            Exact Gal(Q(J[4])/Q) == C2^2:C4 Verification of Smith Case 2.13 with P_0 = 1,
--            and Universal All-3-mod-8 Arbitrary-omega Pure 2-Descent Theorem)
#print axioms fC_expanded
#print axioms genus2_discriminant_512
#print axioms phi1_phi2_bielliptic_identities
#print axioms phi_pullback_differentials_basis
#print axioms schaefer_differences_in_K2_subgroup
#print axioms K2_subgroup_order_8
#print axioms G0_is_exact_group_order_16
#print axioms all25Submodules_valid_and_complete
#print axioms smith_potentially_favored_P0_eq_1_and_uncofavored
#print axioms rankin_weight_three_quarters_saving
#print axioms centralizer_tau_characterization
#print axioms smith_unique_identity_automorphism
#print axioms smith_no_universal_selmer_and_morgan_parity
#print axioms theorem_all_3mod8_valuation_locking
#print axioms theorem_all_3mod8_2adic_witnesses
#print axioms theorem_all_3mod8_selmer_exact_rank

-- Module 11: RouteBCBreakthrough.lean (v6.0.0: Surface Invariants & Circumcircle/Confocal
--            Curves, Universal Prime-Kernel 2-Adic Floor Jump v_all(p) >= 3 & 240|L,
--            Complete Pure-2-Descent Semiprime Classification on Jac(C^d)/Q,
--            Explicit Brauer-Manin Families A_{(3,5)} & A_{(1,1)}, Semiprime Densities)
#print axioms surface_invariants_and_bogomolov_nogo
#print axioms circumcircle_P1_identities
#print axioms circumcircle_Qsqrt2_witness
#print axioms confocal_ellipse_identities
#print axioms confocal_j_invariants
#print axioms confocal_curve_2adic_empty
#print axioms prime_coset_Cp1p_floor_ge_3
#print axioms prime_coset_Cneg111_sophie_germain_and_floor_ge_3
#print axioms prime_kernel_240_and_3120_div_L
#print axioms jac_2adic_witnesses_5_7_10_14
#print axioms jac_pure_2descent_rank0_families
#print axioms jac_pure_2descent_rank_le_1_families
#print axioms brauer_manin_A35_exact_identities
#print axioms brauer_manin_A35_pi2_cancellation
#print axioms semiprime_pure_algebra_densities

-- Module 12: FrontierABC.lean (v7.0.0: Channel C Arbitrary-Rank Quartic Cross-Reciprocity
--            Brauer-Manin Laws B_p, A_{(p,q5)}, A_{(p,q1)} & 4-Colour Tangents; Channel A1
--            2-Adic Richelot Pullback Parity, All-3-mod-8 Odd Upgrade, Complete s2=1 Semiprime
--            Parity Splitting & Arbitrary-Rank All-5-mod-8 Collapse; Channel B Surface Adjunction,
--            Log Chern Numbers & Low-Degree Sym^m Omega^1 Vanishing)
#print axioms brauer_manin_Bp_exact_identities
#print axioms primary_pi_p_mod8_square
#print axioms law_C2_mod8_dichotomy_and_pi2_cancellation
#print axioms brauer_manin_4colour_tangent_identities
#print axioms richelot_dual_pullback_Q1_Q2
#print axioms theorem_all_3mod8_odd_always_kills_2d
#print axioms semiprime_s2_eq_1_explicit_parity_splitting
#print axioms theorem_all_5mod8_selmer_2adic_collapse
#print axioms surface_adjunction_log_chern_and_symdiff_vanishing

-- Module 13: AsymptoticAndGeometryV8.lean (v8.0.0: Tail 1 Universal 100% Fixed-Kernel
--            Side-Length Exclusion for All L & All ell; Tail 2A 100% Thin-Set Exclusion
--            on A(X) for 1-Colour & Adjacent 2-Colour; Tail 2B Arbitrary-t A_1 Exact
--            Selmer Involution & One-Line Z[sqrt 2] Bilinear Identities; Phase 2 Canonical
--            Kummer-K3 Collapse K_all ~= Kum(E_1 x E_1), Genus-3 Ciani Quartic Fibration C_s,
--            Heron-Colouring Identities & H_s Obstruction, Smooth Bidouble Bogomolov Cover
--            Y_{2,2} with c_1^2 = 736 > 704 = c_2, and 3-Adic Valuation Minimum Law)
#print axioms tail1_modL_split_prime_and_forbidden_densities
#print axioms tail2A_adjacent_and_1colour_gaussian_identities
#print axioms tail2B_A1_selmer_involution_and_exact_rank
#print axioms tail2B_bilinear_conjugation_and_density_bounds
#print axioms canonical_kummer_Kall_and_naked_system
#print axioms ciani_quartic_Cs_discriminant_and_Es_quotient
#print axioms heron_colouring_exact_identities_and_obstruction
#print axioms bogomolov_bidouble_cover_Y22_chern_numbers
#print axioms three_adic_logarithm_coefficient_exact

-- Module 14: ProductMotiveAndSlicesV9.lean (v9.0.0: Exact Char-0 Product-of-Two-Genus-2-Curves
--            Factorization via C_D19/Q & Single-Point Norm Collapse on E_n(Q(i)), Fixed-Kernel
--            X_tilde_n Orbifold Bogomolov Positivity (+8 > 0) & Exact Motivic/Hodge/Galois
--            Decomposition of S_tilde, Smooth Enriques Quotient E_D19 & Diagonal K3 K_diag,
--            Unique Twist-Independent Orbifold Differential omega_2 Extracting Inscribed Circle,
--            and Universal Concentric-Circle, Coaxial-Circle & Center-Ray Slice Exclusions)
#print axioms product_surface_char0_identity_and_E1_iso
#print axioms single_point_norm_collapse_and_En_Qi_formula
#print axioms fixed_kernel_Xn_bogomolov_and_motive_betti_balances
#print axioms enriques_involution_and_diagonal_K3_identity
#print axioms unique_orbifold_omega2_inscribed_circle_discriminant
#print axioms concentric_circle_exclusion_and_R2_identities
#print axioms coaxial_circle_pythagorean_forcing_and_Ec12
#print axioms center_ray_mod6_forcing_and_pythagorean_Gpq

-- Module 15: CenterRayChabautyHilbertV10.lean (v10.0.0: Section 13.1 Errata Fixes —
--            E_+ x E_- Q-Quotients of C_D19 & Two-Layer Y_n vs X_tilde_n Invariants;
--            Explicit Shifted Coset W_0 + E_n(Q) + [i]E_n(Q) & Strict Converse Bijection;
--            Center-Ray 100% Density-Zero Diagonal Support & 12|pq Forcing; Kernel-Ray
--            Bridge & Char-0 Reciprocal Quotients F_+-; Zero-Computation (7,7) Prime-Ray
--            Obstruction & Genus-17 Local/Hasse-Weil Thresholds; 3-Adic Siksek-Coleman
--            Four-Corner Phases & Contraction Determinant Lemma; Z_2[sqrt 2] Hilbert
--            Reciprocity Bimultiplicative Law & F_2 Linear Independence; and Exact Char-0
--            Center-Radius Product Law, Sum-of-Two-Squares Law & Inscribed-Disk Bound)
#print axioms CD19_Q_quotients_Eplus_Eminus_and_two_layer_invariants
#print axioms shifted_coset_W0_and_strict_converse_bijection
#print axioms center_ray_diagonal_support_and_mod12_forcing
#print axioms center_ray_kernel_bridge_and_reciprocal_Fpm_identities
#print axioms zero_computation_7mod8_ray_obstruction_and_hasse_weil
#print axioms three_adic_siksek_chabauty_determinant_and_phase_identities
#print axioms hilbert_reciprocity_Z2sqrt2_and_exact_joint_moment_identities
#print axioms center_radius_product_law_and_inscribed_disk_bound

-- Module 16: QuarticBMRamifiedChabautyV11.lean (v11.0.0: Five-Line Unramified
--            Quaternion Algebra B_d = (w+u, d) & 49/64 (1009/1024) Semiprime Upgrade;
--            Ramified 3-adic e_3=1 F_9 Shifted Phase Law & Complete n=161, ell=3 Kill;
--            Split 5-adic Siksek-Coleman Contraction Lemma (Zero Valuation Loss, 29/30);
--            Char-0 Ciani Quotient Morphism Identity & Genus-3 Hasse-Weil Threshold;
--            Diagonal-Parallel Lines (100% Excluded) & J_1, J_2; and Adjacent-Corner
--            Circles, Vertex Rays (100% Excluded), & Mod-4 Vertical Lines 5/6 Exclusion)
#print axioms quartic_BM_algebra_Bd_identities_and_semiprime_density
#print axioms ramified_3adic_e3_eq_1_F9_phase_law_and_killing_certificate
#print axioms split_5adic_siksek_chabauty_contraction_lemma
#print axioms ciani_quotient_morphism_discriminant_identity
#print axioms diagonal_parallel_lines_and_elliptic_quotients
#print axioms adjacent_circles_vertex_rays_and_vertical_lines_exclusions

-- Module 17: QuadraticChabautyModularTunnellV12.lean (v12.0.0: Concentric-Circle
--            Even Degree-6 Bi-Elliptic Curve & Exact Inversion R <-> 1/(2R),
--            Center-Ray Palindromic Bi-Elliptic Model H_mu & C-Cancellation,
--            Tunnell 45-Deg Rotation & Sturm Bounds B=128/256 & S_7 Vanishing,
--            Universal UFD Mod-128 Theorem for ALL (1,1) Semiprimes, Explicit
--            Smooth Enriques Model E_D19 & Pullback (-1,2n) [note: ramified at node;
--            see Module 27], and Direct Q(i) Bi-Elliptic Coupling & Kummer Splitting)
#print axioms concentric_bielliptic_inversion_and_degeneracy_v12
#print axioms center_ray_palindromic_bielliptic_and_discriminant_v12
#print axioms tunnell_45deg_sturm_and_S7_Bpure_vanishing_v12
#print axioms Bpure_semiprime_11_UFD_mod128_theorem_v12
#print axioms enriques_surface_explicit_model_and_azumaya_pullback_v12
#print axioms direct_bielliptic_coupling_CD19_Qi_and_kummer_splitting_v12

-- Module 18: CoveringCollectionsS8TunnellGenus3QCV13.lean (v13.0.0: Universal
--            Complete Q-Factorization of H_mu & First r=3>g=2 Etale 2-Covering
--            Collection + QC Kill of Ray 19/12 -> 179/179=100% Center Rays p<=24;
--            Mod-128 Prime Parity Collapse Breaking the s_8=2 Wall on A_{1,80};
--            Universal Arbitrary-omega(n) (k>=3) UFD Sign-Pairing Vanishing of
--            B_pure(n) mod 128; and Zero-log_p Even & Non-Even Symmetrized
--            Genus-3 Bi-Quartic QC on Vertical Lines x=1/8 and x=1/20 -> 16/17!)
#print axioms center_ray_complete_Q_factorization_and_ray1912_v13
#print axioms mod128_prime_parity_collapse_and_A180_tallies_v13
#print axioms Bpure_arbitrary_omega_ge_3_UFD_vanishing_v13
#print axioms vertical_line_1_8_genus3_identities_and_local_bounds_v13
#print axioms vertical_line_1_20_genus3_identities_and_local_bounds_v13

-- Module 19: ShiftedSelfQCAllLinearPencilsConcentricV14.lean (v14.0.0:
--            Single-Curve Shifted Self-Product QC on Vertical Line x=7/24 ->
--            17/17 = 100% Vertical Lines q<=24; Universal 12|q Obstruction &
--            Sqrt(2) Irrationality at Infinity -> 100% All 3 Linear Pencils q<=24;
--            Universal 3 mod 8 Prime Obstruction & 6|pq on Concentric Circles;
--            Zero-Trivial-Point C_12 x C_13 & r=3 Concentric R=5/12 -> 100% q<=12
--            & 100% Integer R<=71; and A_{1,80}(50,000) Rank-0 Completeness)
#print axioms vertical_line_7_24_shifted_self_QC_identities_v14
#print axioms diagonal_parallel_12_div_q_and_sqrt2_infinity_v14
#print axioms concentric_circle_3mod8_prime_obstruction_and_6div_pq_v14
#print axioms concentric_pair_quotient_no_trivial_points_and_R512_v14
#print axioms A180_50000_rank0_completeness_tallies_v14

-- Module 20: GlobalGeometryBridgesDouble8RankV15.lean (v15.0.0: Complete
--            Classification of All Genus-0 & Genus-1 Curves on Every Fixed-Kernel
--            Surface Y_tilde_n & Sp(Y_tilde_n) cap U_n = empty; Effective Bogomolov
--            Theorem on Y_{2,2} via Char-0 Regular Symmetric 4-Differential
--            omega_4^(1) -> Zero Non-Degenerate Rational Curves on Y_{2,2,C};
--            Universal Six-Pencil Kernel-Slice Bridge Atlas, Elementary 3-Line
--            Concentric r === 3 (mod 4) Exclusion & Zero-Computation Arbitrary-Rank
--            Infinite Family x = 1/(p^k + 1) + 15,201/15,201 Vertical Lines q<=316;
--            Standalone Curve-Intrinsic Pure 2-Isogeny Descent Infinite Families I
--            & Generalized II on E_2(a, 2b); and Universal Q(zeta_16)^+-Twist
--            Double 8-Rank Laws & Single-Class-Number Mod-64 Semiprime Collapse)
#print axioms fixed_kernel_Yn_elliptic_curve_classification_v15
#print axioms effective_bogomolov_Y22_quartic_differential_and_genera_v15
#print axioms six_pencil_kernel_slice_bridges_and_unit_fraction_family_v15
#print axioms standalone_2isogeny_infinite_families_E2_v15
#print axioms double_8rank_mod16_laws_and_single_h4_mod64_collapse_v15

-- Module 21: Mod256SturmGGLHyperbolicityV16.lean (v16.0.0: Exact Mod-256 Sturm-
--            Tunnell Master Theorem in M_2(Gamma_H(2048)) Breaking the s_{16}=2
--            Prime Wall & omega=3 Wall; Universal Arbitrary-omega(n) All-Signature
--            Canonical Redei-Kernel Double 8-Rank Master Law mod 2^{t+2}; Strong
--            Green-Griffiths-Lang Hyperbolicity of Y_{2,2,C} and S_tilde_C via
--            7-Dimensional Char-0 Sym^6 System; Cross-Pencil Elliptic Isomorphism
--            Atlas; and Quadruple Standalone Pure 2-Isogeny Descent Families)
#print axioms mod256_sturm_level2048_and_psi_parity_identities_v16
#print axioms universal_arbitrary_omega_Delta_w_double_8rank_identities_v16
#print axioms green_griffiths_lang_Y22_sym6_tangent_lift_deg_bound_v16
#print axioms cross_pencil_elliptic_isomorphisms_J_Fpm_C03_v16
#print axioms quadruple_standalone_2isogeny_families_J_AB_v16

-- Module 22: CornerIncidenceVertexRayEstarMod256V17.lean (v17.0.0: Universal
--            Corner-Incidence Obstruction on Original Surface S_tilde_C, Non-CM
--            j=128 E_{hat 0} & Multi-Section Non-Existence; Universal Vertex-Ray
--            24|L Gaussian-Square Forcing & Ramified pi_2-Adic Formal-Log Clash;
--            Universal Single-Slope Lifting Identity, F_pm(n,m)^(d) Collapse &
--            E_five Rank-0 Annihilation Beating rank(E_d)=2; Arbitrary-Corank
--            2-Adic Class-Number Floors & Complete Semiprime Mod-64 Collapse;
--            and Complete Arbitrary-omega(n) UFD Classification of B_pure+B_256 mod 256)
#print axioms corner_incidence_orbifold_differential_and_nonCM_v17
#print axioms vertex_ray_24_div_L_gaussian_factorization_and_pi2_parity_v17
#print axioms single_slope_lifting_identity_Fpm_collapse_and_Efive_v17
#print axioms corank_class_floor_and_semiprime_mod64_collapse_v17
#print axioms arbitrary_omega_UFD_mod256_classification_v17

-- Module 23: SignedHalfSumRichelotCountingV18.lean (v18.0.0: Signed Half-Sum
--            Pencil C_t, Sextic-Slice Unification S cap {n=2tq} ~= C_t, Cyclic C_4
--            Gaussian 4th-Power Lift, Two-Step Rational (2,2)-Richelot Chain onto
--            Canonical Q(sqrt 2)-Split Model C_t^Way2, Universal Closed-Form 4-Torsion
--            on C_t^(+) & C_t^Way2, Generic 2-Descent Rank-0 Identities, Complete
--            Adelic Density 11041/27648 & Salberger Exponents, Three-Corner Uniform
--            Mordell-Lang & Common-Squareclass Pell Model, and Orthogonal-Block 6x6 F_2
--            Simultaneous 2-Selmer Preservation System)
#print axioms signed_halfsum_distance_and_elliptic_identities_v18
#print axioms signed_halfsum_cyclic_quartic_gaussian_lift_v18
#print axioms sextic_surface_cubic_inverse_and_slice_unification_v18
#print axioms richelot_step1_and_step2_canonical_way2_v18
#print axioms universal_4torsion_Ct_plus_and_Way2_v18
#print axioms way2_generic_2descent_norm_and_P4_image_v18
#print axioms signed_halfsum_adelic_density_and_salberger_exponents_v18
#print axioms three_corner_uniform_model_and_polarization_deg_v18
#print axioms orthogonal_block_six_equation_linear_system_v18
#print axioms v18_richelot_circle_census_tallies_v18

-- Module 24: DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean (v19.0.0:
--            Whole-Plane Denominator Bound N_den(Q) << Q^{3/4} (log 2Q)^C,
--            Corrected Richelot Correspondence Sign (+4t) & Positive-Sign Dual H_t^*,
--            Pythagorean Circle Quintic over Q(s) & t=3/5 Infinite-Order Mumford Divisor,
--            Paired Elliptic Sieve & Five-Covering Algebra, Elliptic Quotient E(Q(s))
--            Generator S & Height 4/5, Generic Signed Fibre Least Degree 4 & Gonality 4,
--            Three-Prime Denominator Sign-Matrix Theorem, S-Adic Subspace Theorem
--            Degree-7 Filtration (h=344, W=2535, surplus 127), Lines/Circles/Conics
--            Classification & 4|q, and Smooth Plane Cubics Genus >= 3)
#print axioms whole_plane_denominator_weighted_initial_and_exponents_v19
#print axioms corrected_richelot_correspondence_sign_and_positive_dual_v19
#print axioms pythagorean_circle_monic_quintic_and_4torsion_v19
#print axioms paired_elliptic_sieve_quotient_maps_and_five_coverings_v19
#print axioms elliptic_quotient_pythagorean_section_S_and_height_4_5_v19
#print axioms generic_signed_fibre_bisection_trisection_gonality4_v19
#print axioms three_prime_denominator_sign_matrix_and_integral_diff_v19
#print axioms subspace_theorem_degree7_filtration_and_surplus_v19
#print axioms lines_circles_conics_exceptions_and_dyadic_4divq_v19
#print axioms smooth_plane_cubic_genus_ge_3_and_quadric_tangent_v19

-- Module 25: SingularSexticTriangleOrbifoldFixedSupportV20.lean (v20.0.0:
--            Hidden Non-Degenerate Rational Sextic D: (T-1)^2(T-3)+U^2V^2 = 0,
--            Mod-3 Descent on a^2+b^2=3d^2 & Eight Rational Nodes/Hessians,
--            Signed Half-Sum Pencil Discriminants/Resultants & 2t^2=1 Genus-0 Collapse,
--            Two-Puncture Laurent Parametrization & ODE, Hecke (2,4,infty) Triangle Group
--            Matrices & Exact Prime Bound p^(e-1)(p+1) <= 4 => p=3,e=1, Exact Y_{2,2}
--            Pullback Factorizations & Genus 17 Compatibility, Gaussian Bidegree-(N,N)
--            Function Space V_N & 2/7 Slope, and Weighted (3,1)-Jet g^3|q / Sharp
--            (4*sqrt(7)-7)/9 Bound & p=37 Local Witness)
#print axioms hidden_rational_sextic_normalization_and_roots_v20
#print axioms sextic_conic_mod3_descent_and_nodes_v20
#print axioms halfsum_pencil_discriminants_resultants_and_genus0_collapse_v20
#print axioms two_puncture_sextic_laurent_and_ode_v20
#print axioms hecke_triangle_group_matrices_and_prime_bound_v20
#print axioms sextic_Y22_pullback_factorizations_and_genus17_v20
#print axioms gaussian_bidegree_filtration_and_two_sevenths_v20
#print axioms weighted_jet_g3_kappa_and_p37_witness_v20

-- Module 26: Counting712Topology24DivQOrbitsV21.lean (v21.0.0:
--            Angular Polarizations, Degree-32 Monomials & t_i=1/4 Barrier [note:
--            analytic Q^{7/12+eps} theorem withdrawn in v22]; Universal 24|q &
--            Integer Pair-Sum Exclusions (upgraded to N_opp>=97, N_adj>=12 in v22);
--            Unramified Brauer Class alpha & Q_2/K_2 Witnesses; British-Flag Quartet &
--            Half-Sum Denominator Pigeonhole; Distance Y in P^4 & Difference Sextic Cubics;
--            Smooth-Locus Quadratic Covers (4 at 24 nodes + 1 at 32 nodes); Elliptic-Image
--            2-Isogeny & Quintic Discriminant; and Pythagorean Circle |m|=1 Genus-4,
--            Ulmer-Urzua Cutoff, 2-Saturation Descents & Sec 17 Rank-Jump Family)
#print axioms angular_polarizations_degree32_and_counting_barrier_v21
#print axioms universal_24_div_q_and_integer_pair_sum_exclusions_v21
#print axioms brauer_class_identities_and_local_witnesses_v21
#print axioms british_flag_quartet_and_halfsum_denominator_pigeonhole_v21
#print axioms distance_model_difference_sextic_and_cubics_v21
#print axioms smooth_locus_quadratic_covers_and_24node_bound_v21
#print axioms elliptic_plane_isogeny_and_halfsum_quintic_discriminant_v21
#print axioms pythagorean_circle_orbits_2saturation_and_rankjump_v21

-- Module 27: PostAuditUpgradesV22.lean (v22.0.1:
--            Enriques Node Blowup & Nonzero Residue [-1] in Q(sqrt 2); Sharpened
--            Gaussian Subspace Threshold kappa < (7+sqrt 33)/32; Exhaustive Kernel-
--            Checked Mod-11 Two-Chart Exclusions, B_N Companion Elliptic Derivation,
--            N_opp >= 97, N_adj >= 12 & Radius-sqrt(17/2) Disk; Counterexample 67609
--            & Universal 2^{t-2}(Delta-1) Identity + Full 817/817 Census; and
--            Exact 4+1 Nodal Double-Cover Count, Shifted-Kummer & Galois-Picard Ranks)
#print axioms enriques_node_ramification_blowup_v22
#print axioms gaussian_row_cap_kappa_7_sqrt33_v22
#print axioms pairsums97_mod11_and_radius_sqrt17_2_disk_v22
#print axioms double8_counterexample_67609_and_mod256_census_v22
#print axioms nodal_double_cover_count_4_plus_1_and_picard_v22

-- Module 28: Adjacent225Deg38SelfMapsRadiusV23.lean (v23.0.0:
--            Corrected C_mid -> E_1 & C_edge -> E_edge Birational Maps; Balanced
--            Mod-3 Exclusion, Elliptic Quotient E_N & N_adj >= 225 Filter; Canonical
--            Self-Map Laurent Identity & Order-128 Rigidity; Contact-Determinant
--            Degree-38 Envelope & Sym^m (m<=20) / E_{2,m} (m<=4); and Prescribed-
--            Radius Forms, 71/120 4-Class Descent, Diagonal Quotient & (3/4, 5/4) Witness)
#print axioms corrected_midline_and_edge_weierstrass_maps_v23
#print axioms adjacent_225_norm_law_elliptic_quotient_and_mod3_v23
#print axioms dominant_self_maps_laurent_identity_and_order128_v23
#print axioms contact_envelope_deg38_and_symdiff20_v23
#print axioms prescribed_radius_forms_hasse71_quarter_density_v23

-- Module 29: CompleteHyperbolicityHeckeTheoremFV24.lean (v24.0.0: Complete
--            Strong GGL Hyperbolicity of Y_{2,2,C} (115 <= deg G <= 115,
--            E_38 -> empty); h_inf=1 Elliptic Laurent Determinant & Complex
--            (g=1, d<=4) Equal-Pole Forcing; Real g=0, d<=4 Universal
--            Weierstrass (X,Y) & Z[sqrt 2] 4x4 Determinants; Universal Hecke
--            (2,4,inf) Rigidity in Gamma_0(2)^+ mod p^2; Real (g=0, h_inf=3)
--            Triangle-Inequality & Laurent Contradictions; and Polynomial
--            Parabola/Cubic (m=2,3) Genus >= 2 P_10 Cascade Identities)
#print axioms y22_complete_ggl_hyperbolicity_degree_balance_v24
#print axioms h1_elliptic_laurent_determinant_and_g1_d4_force_v24
#print axioms real_g0_deg3_and_deg4_weierstrass_XY_identities_v24
#print axioms hecke_universal_rigidity_gamma02_mod_p2_v24
#print axioms real_g0_h3_triangle_inequality_and_laurent_contradictions_v24
#print axioms polynomial_parabola_cubic_genus_ge_2_identities_v24

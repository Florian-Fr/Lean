module

public import TopComb.FaceRingLocalCohomology.PartitionStrand

/-!
# Dimensions of reductions along the partition complex

Let `Q → P → N → 0` be an exact sequence of graded modules over a commutative algebra `A`, and let
`x_1, …, x_D ∈ A` be elements that raise the degree by one. The image of `Q` in `P / (x) P` and the
quotient `N / (x) N` add up to `P / (x) P` in each degree.

* `TopComb.ManifoldFaceNumbers.smulRange`: the submodule `x_1 M + … + x_D M`.
* `TopComb.ManifoldFaceNumbers.finrank_map_piece_add`: the formula for the dimensions.
* `TopComb.ManifoldFaceNumbers.finrank_reduction_partition`: for the first terms
  `k[K] → P^1 = ∏_v k[st v]` of the partition complex of a simplicial complex `K` and for linear
  forms `x_1, …, x_D` that are regular on all terms `P^n`, `n ≥ 1`: the dimension of
  `k[K] / (x)` in degree `s` exceeds that of its image in `P^1 / (x) P^1` by
  `(D choose s) · dim H̃_{s-1}(K)`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing
  TopComb.MonomialIdeals RingTheory.Sequence TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

universe u v

section General

variable {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A] {D : ℕ} (x : Fin D → A)

/-- The submodule `x_1 M + … + x_D M`. -/
def smulRange (M : Type*) [AddCommGroup M] [Module A M] : Submodule A M :=
  LinearMap.range (∑ i, (LinearMap.lsmul A M (x i)).comp (LinearMap.proj (φ := fun _ => M) i))

theorem mem_smulRange {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    m ∈ smulRange x M ↔ ∃ n : Fin D → M, m = ∑ i, x i • n i := by
  refine exists_congr fun n => ?_
  rw [LinearMap.sum_apply]
  exact eq_comm

variable {x}
variable {N P Q : Type v}
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
  [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
  [AddCommGroup Q] [Module A Q] [Module k Q] [IsScalarTower k A Q]

variable (k x) in
/-- The projection `M → M / (x_1 M + … + x_D M)`. -/
abbrev redMap (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    M →ₗ[k] M ⧸ smulRange x M := (smulRange x M).mkQ.restrictScalars k

theorem redMap_eq_zero_iff {m : N} : redMap k x N m = 0 ↔ ∃ n : Fin D → N, m = ∑ i, x i • n i :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_smulRange x)

/-- The homology of a strand in the last degree. -/
theorem finrank_strand_homology_self (G : PieceProj k x N) (s : ℕ)
    [Module.Finite k (G.piece s)] :
    Module.finrank k ((strand G s).homology s) =
      Module.finrank k ((G.piece s).map (redMap k x N)) :=
  strand_homology_self G s _ fun _ => redMap_eq_zero_iff

variable {GQ : PieceProj k x Q} {GP : PieceProj k x P} {GN : PieceProj k x N}
  {φ : Q →ₗ[A] P} {ψ : P →ₗ[A] N}

/-- **Reductions along an exact sequence** `Q → P → N → 0` of graded modules. -/
theorem finrank_map_piece_add (hφ : IsPieceMap GQ GP φ) (hψ : IsPieceMap GP GN ψ)
    (hex : Function.Exact φ ψ) (hsurj : Function.Surjective ψ) (s : ℕ)
    [Module.Finite k (GP.piece s)] :
    Module.finrank k ((GQ.piece s).map ((redMap k x P).comp (φ.restrictScalars k))) +
        Module.finrank k ((GN.piece s).map (redMap k x N)) =
      Module.finrank k ((GP.piece s).map (redMap k x P)) := by
  have hle : smulRange x P ≤ (smulRange x N).comap ψ := by
    intro m hm
    obtain ⟨n, rfl⟩ := (mem_smulRange x).mp hm
    exact (mem_smulRange x).mpr ⟨fun i => ψ (n i), by simp only [map_sum, map_smul]⟩
  let ψ' : (P ⧸ smulRange x P) →ₗ[k] (N ⧸ smulRange x N) :=
    (Submodule.mapQ _ _ ψ hle).restrictScalars k
  have hψ' : ∀ p, ψ' (redMap k x P p) = redMap k x N (ψ p) := fun p => rfl
  let W := (GP.piece s).map (redMap k x P)
  have hfin : Module.Finite k W := Module.Finite.map _ _
  have h1 := (ψ'.domRestrict W).finrank_range_add_finrank_ker
  have h2 : LinearMap.range (ψ'.domRestrict W) = (GN.piece s).map (redMap k x N) := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨ψ p, GN.mem_piece.mpr ?_, (hψ' p).symm⟩
      rw [← hψ, GP.mem_piece.mp hp]
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj n
      refine ⟨redMap k x P (GP.proj s p), ⟨_, ⟨p, rfl⟩, rfl⟩, ?_⟩
      rw [hψ', hψ, GN.mem_piece.mp hn]
  have h3 : (LinearMap.ker (ψ'.domRestrict W)).map W.subtype =
      (GQ.piece s).map ((redMap k x P).comp (φ.restrictScalars k)) := by
    apply le_antisymm
    · rintro _ ⟨⟨_, p, hp, rfl⟩, hw, rfl⟩
      have h4 : redMap k x N (ψ p) = 0 := hw
      obtain ⟨n, hn⟩ := redMap_eq_zero_iff.mp h4
      choose q hq using fun i => hsurj (n i)
      obtain ⟨m, hm⟩ := (hex (p - ∑ i, x i • q i)).mp (by
        rw [map_sub, hn, map_sum, sub_eq_zero]
        exact sum_congr rfl fun i _ => by rw [map_smul, hq])
      refine ⟨GQ.proj s m, ⟨m, rfl⟩, ?_⟩
      change redMap k x P (φ (GQ.proj s m)) = redMap k x P p
      rw [hφ, hm, map_sub, GP.mem_piece.mp hp, ← sub_eq_zero, ← map_sub, sub_sub_cancel_left,
        map_neg, neg_eq_zero, map_sum]
      refine redMap_eq_zero_iff.mpr ?_
      rcases s with _ | s
      · exact ⟨0, by simp [GP.proj_smul_zero]⟩
      · exact ⟨fun i => GP.proj s (q i), sum_congr rfl fun i _ => GP.proj_smul_succ i s _⟩
    · rintro _ ⟨m, hm, rfl⟩
      have h5 : φ m ∈ GP.piece s := GP.mem_piece.mpr (by rw [← hφ, GQ.mem_piece.mp hm])
      refine ⟨⟨redMap k x P (φ m), φ m, h5, rfl⟩, ?_, rfl⟩
      change redMap k x N (ψ (φ m)) = 0
      rw [(hex _).mpr ⟨m, rfl⟩, map_zero]
  have h4 : Module.finrank k (LinearMap.ker (ψ'.domRestrict W)) =
      Module.finrank k ((GQ.piece s).map ((redMap k x P).comp (φ.restrictScalars k))) := by
    rw [← h3]
    exact (Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq
  rw [h2, h4, add_comm] at h1
  exact h1

omit [IsScalarTower k A P] in
/-- The dimensions of the parts in an exact sequence `0 → Z → Q → P → N → 0`. -/
theorem finrank_piece_add (hφ : IsPieceMap GQ GP φ) (hψ : IsPieceMap GP GN ψ)
    [IsScalarTower k A P]
    (hex : Function.Exact φ ψ) (hsurj : Function.Surjective ψ) (p : ℕ)
    [Module.Finite k (GP.piece p)] [Module.Finite k (GQ.piece p)] :
    Module.finrank k (GQ.piece p) + Module.finrank k (GN.piece p) =
      Module.finrank k (GP.piece p) +
        Module.finrank k ((LinearMap.ker (φ.restrictScalars k) ⊓ GQ.piece p : Submodule k Q)) := by
  have h1 := ((φ.restrictScalars k).domRestrict (GQ.piece p)).finrank_range_add_finrank_ker
  have h2 := ((ψ.restrictScalars k).domRestrict (GP.piece p)).finrank_range_add_finrank_ker
  have h3 : LinearMap.range ((ψ.restrictScalars k).domRestrict (GP.piece p)) = GN.piece p := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rintro _ ⟨m, hm, rfl⟩
      exact GN.mem_piece.mpr ((hψ p m).symm.trans (congrArg ψ (GP.mem_piece.mp hm)))
    · rintro n hn
      obtain ⟨m, rfl⟩ := hsurj n
      exact ⟨GP.proj p m, ⟨m, rfl⟩, (hψ p m).trans (GN.mem_piece.mp hn)⟩
  have h4 : (LinearMap.ker ((ψ.restrictScalars k).domRestrict (GP.piece p))).map
      (GP.piece p).subtype = LinearMap.range ((φ.restrictScalars k).domRestrict (GQ.piece p)) := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rintro _ ⟨⟨m, hm⟩, h, rfl⟩
      obtain ⟨y, hy⟩ := (hex m).mp h
      exact ⟨GQ.proj p y, ⟨y, rfl⟩, (hφ p y).trans ((congrArg _ hy).trans (GP.mem_piece.mp hm))⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨⟨φ m, GP.mem_piece.mpr (by rw [← hφ, GQ.mem_piece.mp hm])⟩, (hex _).mpr ⟨m, rfl⟩, rfl⟩
  have h5 := (Submodule.equivMapOfInjective _ (GP.piece p).injective_subtype
    (LinearMap.ker ((ψ.restrictScalars k).domRestrict (GP.piece p)))).finrank_eq
  have h6 : (LinearMap.ker ((φ.restrictScalars k).domRestrict (GQ.piece p))).map
      (GQ.piece p).subtype = LinearMap.ker (φ.restrictScalars k) ⊓ GQ.piece p := by
    ext m
    constructor
    · rintro ⟨⟨m, hm⟩, h, rfl⟩
      exact ⟨h, hm⟩
    · rintro ⟨h, hm⟩
      exact ⟨⟨m, hm⟩, h, rfl⟩
  have h7 := (Submodule.equivMapOfInjective _ (GQ.piece p).injective_subtype
    (LinearMap.ker ((φ.restrictScalars k).domRestrict (GQ.piece p)))).finrank_eq
  rw [h4] at h5
  rw [h6] at h7
  rw [h3] at h2
  omega

end General

/-! ### The partition complex -/

section Partition

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι} {D : ℕ} {x : Fin D → MvPolynomial ι k}
  (hx : ∀ i, (x i).IsHomogeneous 1)

/-- **The reduction of the face ring and of the face rings of the stars of the vertices.** Let
`x_1, …, x_D` be linear forms that are a regular sequence on the terms `P^n`, `n ≥ 1`, of the
partition complex of `K`. The dimension of `k[K] / (x)` in degree `s` is the sum of
`(D choose s) · dim H̃_{s-1}(K; k)` and of the dimension of the image in `P^1 / (x) P^1`. -/
theorem finrank_reduction_partition (hreg : ∀ n, IsWeaklyRegular
    ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ (n + 1)) ((List.finRange D).map x)) (s : ℕ) :
    Module.finrank k (((partitionGrading k K hx 0).piece s).map ((redMap k x _).comp
        ((partitionMap k K 0).restrictScalars k))) +
      D.choose s * Module.finrank k (homologyOfCard k (augFaces K) s) =
        Module.finrank k (((partitionGrading k K hx 0).piece s).map (redMap k x _)) := by
  let GQ := partitionGrading k K hx 0
  let GP := quotProj (isGradedSubmodule_vanishing (k := k) (K := K) 1) x hx
  let GN := partitionGrading k K hx 1
  have hφ : IsPieceMap GQ GP (partitionMap k K 0) := fun q m => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact congrArg Submodule.Quotient.mk (compProj_cobdry q f).symm
  have hψ : IsPieceMap GP GN (partitionQuot k K 1) := fun q m => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rfl
  have fQ : ∀ p, Module.Finite k (GQ.piece p) := fun p =>
    finite_quotProj_piece (isGradedSubmodule_coboundaries (k := k) (K := K) 0) x hx p
  have fP : ∀ p, Module.Finite k (GP.piece p) := fun p =>
    finite_quotProj_piece (isGradedSubmodule_vanishing (k := k) (K := K) 1) x hx p
  have fN : ∀ p, Module.Finite k (GN.piece p) := fun p =>
    finite_quotProj_piece (isGradedSubmodule_coboundaries (k := k) (K := K) 1) x hx p
  have h1 := finrank_map_piece_add hφ hψ (partitionMap_exact 0) (partitionQuot_surjective 1) s
  have eQ := sum_finrank_strand GQ fQ s
  have eP := sum_finrank_strand GP fP s
  have eN := sum_finrank_strand GN fN s
  -- The parts of the kernel.
  have h2 : ∀ p, (Module.finrank k (GQ.piece p) : ℤ) + Module.finrank k (GN.piece p) =
      Module.finrank k (GP.piece p) +
        if p = 0 then Module.finrank k (homologyOfCard k (augFaces K) 0) else 0 := fun p => by
    have := finrank_piece_add hφ hψ (partitionMap_exact 0) (partitionQuot_surjective 1) p
    have h3 : Module.finrank k ((LinearMap.ker ((partitionMap k K 0).restrictScalars k) ⊓
        GQ.piece p : Submodule k _)) =
          if p = 0 then Module.finrank k (homologyOfCard k (augFaces K) 0) else 0 := by
      split_ifs with hp
      · subst hp
        rw [← finrank_ker_partitionMap (k := k) (K := K) 0]
        have : LinearMap.ker ((partitionMap k K 0).restrictScalars k) ⊓ GQ.piece 0 =
            LinearMap.ker ((partitionMap k K 0).restrictScalars k) :=
          inf_eq_left.mpr fun z hz => GQ.mem_piece.mpr (quotMap_zero_of_mem_ker hz)
        rw [this]
        rfl
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
        have : LinearMap.ker ((partitionMap k K 0).restrictScalars k) ⊓ GQ.piece (q + 1) = ⊥ := by
          refine eq_bot_iff.mpr fun z hz => ?_
          exact (GQ.mem_piece.mp hz.2).symm.trans (quotMap_succ_of_mem_ker q hz.1)
        rw [this, finrank_bot]
    rw [h3] at this
    exact_mod_cast this
  -- The Euler characteristics.
  have h3 : ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (D.choose (s - p) * Module.finrank k (GQ.piece p)) +
      ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (D.choose (s - p) * Module.finrank k (GN.piece p)) =
        ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (D.choose (s - p) * Module.finrank k (GP.piece p)) +
          D.choose s * Module.finrank k (homologyOfCard k (augFaces K) 0) := by
    rw [← sum_add_distrib]
    have h4 : (D.choose s * Module.finrank k (homologyOfCard k (augFaces K) 0) : ℤ) =
        ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (D.choose (s - p) *
          if p = 0 then (Module.finrank k (homologyOfCard k (augFaces K) 0) : ℤ) else 0) := by
      rw [sum_eq_single 0 (fun p _ hp => by rw [ite_eq_right hp, mul_zero, mul_zero])
        (fun h => absurd (mem_range.mpr (Nat.succ_pos s)) h), ite_eq_left rfl, pow_zero, one_mul,
        Nat.sub_zero]
    rw [h4, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have h5 := h2 p
    push_cast at h5
    linear_combination ((-1 : ℤ) ^ p * D.choose (s - p)) * h5
  rw [eQ, eP, eN, sum_range_succ, sum_range_succ _ s, sum_range_succ _ s,
    finrank_strand_homology_self, finrank_strand_homology_self, finrank_strand_homology_self] at h3
  have h4 : ∑ p ∈ range s, (-1 : ℤ) ^ p * Module.finrank k ((strand GP s).homology p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := isZero_strand_homology GP
      (koszulCycles_le_koszulBoundaries_of_isWeaklyRegular (hreg 0)) (mem_range.mp hp)
    have := ModuleCat.subsingleton_of_isZero this
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have h5 : ∑ p ∈ range s, (-1 : ℤ) ^ p * Module.finrank k ((strand GQ s).homology p) +
      ∑ p ∈ range s, (-1 : ℤ) ^ p * Module.finrank k ((strand GN s).homology p) =
        D.choose s * (Module.finrank k (homologyOfCard k (augFaces K) 0) -
          (-1) ^ s * Module.finrank k (homologyOfCard k (augFaces K) s)) := by
    have h6 : ∀ n, ∑ p ∈ range n, ((-1 : ℤ) ^ p *
        Module.finrank k (homologyOfCard k (augFaces K) p) +
          (-1) ^ p * Module.finrank k (homologyOfCard k (augFaces K) (p + 1))) =
            Module.finrank k (homologyOfCard k (augFaces K) 0) -
              (-1) ^ n * Module.finrank k (homologyOfCard k (augFaces K) n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [← h6 s, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [finrank_strand_partition hx hreg 0 (mem_range.mp hp),
      finrank_strand_partition hx hreg 1 (mem_range.mp hp), Nat.zero_add, add_comm 1 p]
    push_cast
    ring
  rw [h4, zero_add] at h3
  have h7 : ((-1 : ℤ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h8 : (Module.finrank k ((GQ.piece s).map (redMap k x _)) : ℤ) =
      Module.finrank k ((GP.piece s).map (redMap k x _)) -
        Module.finrank k ((GN.piece s).map (redMap k x _)) +
          D.choose s * Module.finrank k (homologyOfCard k (augFaces K) s) := by
    linear_combination ((-1 : ℤ) ^ s) * (h3 - h5) + (Module.finrank k ((GP.piece s).map
      (redMap k x _)) - Module.finrank k ((GN.piece s).map (redMap k x _)) +
        D.choose s * Module.finrank k (homologyOfCard k (augFaces K) s) -
          Module.finrank k ((GQ.piece s).map (redMap k x _)) : ℤ) * h7
  zify at h1 ⊢
  rw [h8, ← h1]
  ring

end Partition

end TopComb.ManifoldFaceNumbers

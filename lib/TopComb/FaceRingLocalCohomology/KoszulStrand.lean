module

public import TopComb.MonomialIdeals.KoszulTor
public import DifferentialGeometry.Topology.Homology.Algebra.EulerCharacteristic

/-!
# Strands of the Koszul complex of a graded module

Let `A` be a commutative algebra over a field `k`, let `x_1, …, x_d ∈ A` and let `M` be a module
over `A` with projections `π_p : M → M` onto parts `M_p`, `p ∈ ℕ`, such that `x_i M_p ⊆ M_{p+1}` in
the sense that `π_{p+1} (x_i m) = x_i π_p(m)` and `π_0 (x_i m) = 0`. The Koszul complex of `M` for
`x_1, …, x_d` splits into its strands: the strand of degree `s` is the complex
`⨁_{|τ| = s} M_0 → ⨁_{|τ| = s - 1} M_1 → … → M_s`, where `τ ⊆ {1, …, d}`. Its homology at `M_p` is
the part of degree `s` of the Koszul homology in degree `s - p`; for `p = s` it is the part of
degree `s` of `M / (x_1, …, x_d) M`.

* `TopComb.FaceRingLocalCohomology.PieceProj`: the projections `π_p`.
* `TopComb.FaceRingLocalCohomology.strand`: the strand as a cochain complex of vector spaces.
* `TopComb.FaceRingLocalCohomology.sum_finrank_strand`: the Euler characteristic.
* `TopComb.FaceRingLocalCohomology.strand_homology_zero`,
  `TopComb.FaceRingLocalCohomology.strand_homology_succ`,
  `TopComb.FaceRingLocalCohomology.finrank_strand_homology_le`: let `0 → Z → Q → P → Q' → 0` be
  exact, where the Koszul homology of `P` vanishes in positive degrees and `Z` is concentrated in
  degree `0` and annihilated by the `x_i`. Then the homology of the strands of `Q` is that of the
  strands of `Q'`, shifted by one, except for contributions of `Z` at `M_0` and of `P` at `M_s`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals CategoryTheory
  CategoryTheory.Limits

namespace TopComb.FaceRingLocalCohomology

universe u v

variable {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A] {d : ℕ} (x : Fin d → A)

/-- Projections of a module onto its parts of degree `p ∈ ℕ`, for which multiplication by the `x_i`
raises the degree by one. It is not required that the module is the direct sum of these parts. -/
structure PieceProj (k : Type u) [Field k] {A : Type*} [CommRing A] [Algebra k A] {d : ℕ}
    (x : Fin d → A) (M : Type v) [AddCommGroup M] [Module A M] [Module k M] where
  /-- The projection onto the part of degree `p`. -/
  proj : ℕ → M →ₗ[k] M
  proj_proj : ∀ p m, proj p (proj p m) = proj p m
  proj_smul_succ : ∀ i p m, proj (p + 1) (x i • m) = x i • proj p m
  proj_smul_zero : ∀ i m, proj 0 (x i • m) = 0

variable {x}
variable {M N P Q : Type v}
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
  [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
  [AddCommGroup Q] [Module A Q] [Module k Q] [IsScalarTower k A Q]

/-- The part of degree `p`. -/
def PieceProj.piece (G : PieceProj k x M) (p : ℕ) : Submodule k M := LinearMap.range (G.proj p)

omit [IsScalarTower k A M] in
theorem PieceProj.mem_piece (G : PieceProj k x M) {p : ℕ} {m : M} :
    m ∈ G.piece p ↔ G.proj p m = m :=
  ⟨fun ⟨y, hy⟩ => by rw [← hy, G.proj_proj], fun h => ⟨m, h⟩⟩

omit [IsScalarTower k A M] in
theorem PieceProj.proj_koszulBoundary_succ (G : PieceProj k x M) (p : ℕ)
    (f : Finset (Fin d) → M) (τ : Finset (Fin d)) :
    G.proj (p + 1) (koszulBoundary x M f τ) = koszulBoundary x M (fun ρ => G.proj p (f ρ)) τ := by
  have h : ∀ (ρ : Finset (Fin d)) v (m : M), sgn A ρ v • m = sgn ℤ ρ v • m := fun ρ v m => by
    rw [← Int.cast_smul_eq_zsmul A, sgn, sgn]
    push_cast
    rfl
  simp only [koszulBoundary_apply, map_sum, mul_smul, h, map_zsmul, G.proj_smul_succ]

omit [IsScalarTower k A M] in
theorem PieceProj.proj_koszulBoundary_zero (G : PieceProj k x M)
    (f : Finset (Fin d) → M) (τ : Finset (Fin d)) : G.proj 0 (koszulBoundary x M f τ) = 0 := by
  have h : ∀ (ρ : Finset (Fin d)) v (m : M), sgn A ρ v • m = sgn ℤ ρ v • m := fun ρ v m => by
    rw [← Int.cast_smul_eq_zsmul A, sgn, sgn]
    push_cast
    rfl
  simp only [koszulBoundary_apply, map_sum, mul_smul, h, map_zsmul, G.proj_smul_zero, smul_zero,
    sum_const_zero]

/-! ### The strands -/

/-- The part `⨁_{|τ| + p = s} M_p` of the strand of degree `s`. -/
def strandPiece (G : PieceProj k x M) (s p : ℕ) : Submodule k (Finset (Fin d) → M) where
  carrier := {f | (∀ τ, τ.card + p ≠ s → f τ = 0) ∧ ∀ τ, G.proj p (f τ) = f τ}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => map_zero _⟩
  add_mem' hf hg := ⟨fun τ h => by rw [Pi.add_apply, hf.1 τ h, hg.1 τ h, add_zero],
    fun τ => by rw [Pi.add_apply, map_add, hf.2, hg.2]⟩
  smul_mem' c f hf := ⟨fun τ h => by rw [Pi.smul_apply, hf.1 τ h, smul_zero],
    fun τ => by rw [Pi.smul_apply, map_smul, hf.2]⟩

omit [IsScalarTower k A M] in
theorem mem_strandPiece {G : PieceProj k x M} {s p : ℕ} {f : Finset (Fin d) → M} :
    f ∈ strandPiece G s p ↔
      (∀ τ, τ.card + p ≠ s → f τ = 0) ∧ ∀ τ, G.proj p (f τ) = f τ := Iff.rfl

omit [IsScalarTower k A M] in
theorem koszulBoundary_mem_strandPiece {G : PieceProj k x M} {s p : ℕ} {f : Finset (Fin d) → M}
    (hf : f ∈ strandPiece G s p) : koszulBoundary x M f ∈ strandPiece G s (p + 1) := by
  refine ⟨fun τ hτ => ?_, fun τ => ?_⟩
  · rw [koszulBoundary_apply]
    refine sum_eq_zero fun v hv => ?_
    rw [hf.1 _ (by rw [card_insert_of_notMem (mem_compl.mp hv)]; omega), smul_zero]
  · rw [G.proj_koszulBoundary_succ]
    simp only [hf.2]

omit [IsScalarTower k A M] in
theorem strandPiece_eq_bot_of_lt (G : PieceProj k x M) {s p : ℕ} (h : s < p) :
    strandPiece G s p = ⊥ :=
  eq_bot_iff.mpr fun f hf => funext fun τ => hf.1 τ (by omega)

/-- The differential of the strand. -/
def strandDiff (G : PieceProj k x M) (s p : ℕ) : strandPiece G s p →ₗ[k] strandPiece G s (p + 1) :=
  ((koszulBoundary x M).restrictScalars k).restrict fun _ hf => koszulBoundary_mem_strandPiece hf

theorem strandDiff_coe (G : PieceProj k x M) (s p : ℕ) (f : strandPiece G s p) :
    (strandDiff G s p f : Finset (Fin d) → M) = koszulBoundary x M f := rfl

/-- **The strand of degree `s` of the Koszul complex**, as a cochain complex of vector spaces
indexed by the degree in `M`. -/
def strand (G : PieceProj k x M) (s : ℕ) : CochainComplex (ModuleCat.{v} k) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of k (strandPiece G s p))
    (fun p => ModuleCat.ofHom (strandDiff G s p)) fun p => by
      refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_)
      exact koszulBoundary_koszulBoundary x _ f.1

theorem strand_d (G : PieceProj k x M) (s p : ℕ) :
    (strand G s).d p (p + 1) = ModuleCat.ofHom (strandDiff G s p) :=
  CochainComplex.of_d (fun p => ModuleCat.of k (strandPiece G s p))
    (fun p => ModuleCat.ofHom (strandDiff G s p)) p

/-- The part of the strand is a product of copies of the part of degree `p`. -/
def strandPieceEquiv (G : PieceProj k x M) (s p : ℕ) :
    strandPiece G s p ≃ₗ[k] ({τ : Finset (Fin d) // τ.card + p = s} → G.piece p) where
  toFun f τ := ⟨f.1 τ.1, G.mem_piece.mpr (f.2.2 _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun τ => if h : τ.card + p = s then g ⟨τ, h⟩ else 0,
    fun τ h => dite_eq_right h, fun τ => by
      dsimp only
      split_ifs with h
      · exact G.mem_piece.mp (g ⟨τ, h⟩).2
      · exact map_zero _⟩
  left_inv f := Subtype.ext <| funext fun τ => by
    dsimp only
    split_ifs with h
    · rfl
    · exact (f.2.1 τ h).symm
  right_inv g := funext fun τ => Subtype.ext (by simp [τ.2])

theorem card_subtype_card_add {s p : ℕ} (h : p ≤ s) :
    Fintype.card {τ : Finset (Fin d) // τ.card + p = s} = d.choose (s - p) := by
  rw [Fintype.card_subtype, ← card_fin d, ← card_powersetCard, ← powerset_univ, card_fin]
  refine congrArg card (ext fun τ => ?_)
  rw [mem_filter, mem_powersetCard]
  simp only [mem_univ, true_and, subset_univ, powerset_univ]
  omega

omit [IsScalarTower k A M] in
theorem finrank_strandPiece (G : PieceProj k x M) {s p : ℕ} [Module.Finite k (G.piece p)]
    (h : p ≤ s) :
    Module.finrank k (strandPiece G s p) = d.choose (s - p) * Module.finrank k (G.piece p) := by
  rw [(strandPieceEquiv G s p).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
    card_subtype_card_add h, smul_eq_mul]

omit [IsScalarTower k A M] in
theorem finite_strandPiece (G : PieceProj k x M) (s p : ℕ) [Module.Finite k (G.piece p)] :
    Module.Finite k (strandPiece G s p) := Module.Finite.equiv (strandPieceEquiv G s p).symm

theorem finite_strand_X (G : PieceProj k x M) (hG : ∀ p, Module.Finite k (G.piece p)) (s p : ℕ) :
    Module.Finite k ((strand G s).X p) :=
  have := hG p
  finite_strandPiece G s p

/-! ### Euler characteristic -/

/-- The Euler characteristic of a bounded cochain complex of finite-dimensional vector spaces. -/
theorem sum_finrank_X_eq_sum_finrank_homology (C : CochainComplex (ModuleCat.{v} k) ℕ)
    [∀ p, Module.Finite k (C.X p)] {s : ℕ} (h : C.d s (s + 1) = 0) :
    ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * Module.finrank k (C.X p) =
      ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * Module.finrank k (C.homology p) := by
  have h0 : Module.finrank k (C.X 0) =
      Module.finrank k (C.homology 0) + Module.finrank k (LinearMap.range (C.d 0 1).hom) := by
    have : FiniteDimensional k (C.sc' 0 0 1).X₂ := inferInstanceAs (Module.Finite k (C.X 0))
    have h1 := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range
      (C.sc' 0 0 1)
    have h2 : (C.sc' 0 0 1).f = 0 := C.shape _ _ (by simp)
    have h3 : Module.finrank k (LinearMap.range (C.sc' 0 0 1).f.hom) = 0 := by
      rw [h2]
      change Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) = 0
      rw [LinearMap.range_zero, finrank_bot]
    rw [h3, add_zero] at h1
    exact h1.trans (congrArg (· + _) (ShortComplex.homologyMapIso
      (C.isoSc' 0 0 1 (by simp) (by simp))).toLinearEquiv.finrank_eq.symm)
  have hs : ∀ p, Module.finrank k (C.X (p + 1)) = Module.finrank k (C.homology (p + 1)) +
      Module.finrank k (LinearMap.range (C.d p (p + 1)).hom) +
        Module.finrank k (LinearMap.range (C.d (p + 1) (p + 2)).hom) := fun p => by
    have : FiniteDimensional k (C.sc' p (p + 1) (p + 2)).X₂ :=
      inferInstanceAs (Module.Finite k (C.X (p + 1)))
    have h1 := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range
      (C.sc' p (p + 1) (p + 2))
    exact h1.trans (congrArg (· + _ + _) (ShortComplex.homologyMapIso
      (C.isoSc' p (p + 1) (p + 2) (by simp) (by simp))).toLinearEquiv.finrank_eq.symm)
  have key : ∀ n, ∑ p ∈ range (n + 1), (-1 : ℤ) ^ p * Module.finrank k (C.X p) =
      ∑ p ∈ range (n + 1), (-1 : ℤ) ^ p * Module.finrank k (C.homology p) +
        (-1) ^ n * Module.finrank k (LinearMap.range (C.d n (n + 1)).hom) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [sum_range_succ, ih, hs, sum_range_succ _ (n + 1), pow_succ]
      push_cast
      ring
  rw [key, h]
  have h3 : Module.finrank k (LinearMap.range (0 : C.X s ⟶ C.X (s + 1)).hom) = 0 := by
    change Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) = 0
    rw [LinearMap.range_zero, finrank_bot]
  rw [h3, Nat.cast_zero, mul_zero, add_zero]

/-- **The Euler characteristic of a strand.** -/
theorem sum_finrank_strand (G : PieceProj k x M) (hG : ∀ p, Module.Finite k (G.piece p)) (s : ℕ) :
    ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (d.choose (s - p) * Module.finrank k (G.piece p)) =
      ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * Module.finrank k ((strand G s).homology p) := by
  have := finite_strand_X G hG s
  rw [← sum_finrank_X_eq_sum_finrank_homology (strand G s)]
  · refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    have := hG p
    have h1 := finrank_strandPiece G (show p ≤ s by omega)
    change Module.finrank k ((strand G s).X p) = _ at h1
    rw [h1, Nat.cast_mul]
  · rw [strand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_)
    have h1 := (strandDiff G s s f).2
    exact (Submodule.mem_bot k).mp (strandPiece_eq_bot_of_lt G (Nat.lt_succ_self s) ▸ h1)

/-! ### The last term -/

/-- **The homology of the strand of degree `s` at `M_s`** is the part of degree `s` of the quotient
`M / (x_1, …, x_d) M`, that is, the image of `M_s` under a linear map `q` with kernel
`x_1 M + … + x_d M`. -/
theorem strand_homology_self (G : PieceProj k x M) (s : ℕ) [Module.Finite k (G.piece s)]
    {W : Type*} [AddCommGroup W] [Module k W] (q : M →ₗ[k] W)
    (hq : ∀ m, q m = 0 ↔ ∃ n : Fin d → M, m = ∑ i, x i • n i) :
    Module.finrank k ((strand G s).homology s) = Module.finrank k ((G.piece s).map q) := by
  let C := strand G s
  have hfin : Module.Finite k (strandPiece G s s) := finite_strandPiece G s s
  have hX : Module.Finite k (C.X s) := hfin
  have hd0 : C.d s (s + 1) = 0 := by
    refine (strand_d G s s).trans (ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_))
    exact (Submodule.mem_bot k).mp
      (strandPiece_eq_bot_of_lt G (Nat.lt_succ_self s) ▸ (strandDiff G s s f).2)
  -- Evaluation at the empty set.
  let Ψ : strandPiece G s s →ₗ[k] W := q.comp ((LinearMap.proj ∅).comp (Submodule.subtype _))
  have hΨ : LinearMap.range Ψ = (G.piece s).map q := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      exact ⟨f.1 ∅, G.mem_piece.mpr (f.2.2 ∅), rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      refine ⟨⟨fun τ => if τ = ∅ then m else 0, fun τ hτ => ite_eq_right ?_, fun τ => ?_⟩, ?_⟩
      · rintro rfl
        simp at hτ
      · dsimp only
        split_ifs
        · exact G.mem_piece.mp hm
        · exact map_zero _
      · exact congrArg q (show (if (∅ : Finset (Fin d)) = ∅ then m else 0) = m from ite_eq_left rfl)
  have h0 := Ψ.finrank_range_add_finrank_ker
  rw [hΨ] at h0
  -- The kernel is the image of the differential.
  have hker : Module.finrank k (LinearMap.ker Ψ) + Module.finrank k (C.homology s) =
      Module.finrank k (C.X s) := by
    have hbd : ∀ f : Finset (Fin d) → M, koszulBoundary x M f ∅ = ∑ i, x i • f {i} := fun f => by
      rw [koszulBoundary_apply, compl_empty]
      refine sum_congr rfl fun v _ => ?_
      have : sgn A {v} v = 1 := by
        rw [sgn, pos, filter_singleton, ite_eq_right (lt_irrefl v), card_empty, pow_zero]
      rw [insert_empty_eq, this, one_mul]
    have hr : Module.finrank k (LinearMap.range (0 : C.X s ⟶ C.X (s + 1)).hom) = 0 := by
      change Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) = 0
      rw [LinearMap.range_zero, finrank_bot]
    rcases s with _ | p
    · have : FiniteDimensional k (C.sc' 0 0 1).X₂ := hX
      have h1 := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range
        (C.sc' 0 0 1)
      have h2 : (C.sc' 0 0 1).f = 0 := C.shape _ _ (by simp)
      have h3 : Module.finrank k (LinearMap.range (C.sc' 0 0 1).f.hom) = 0 := by
        rw [h2]
        change Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) = 0
        rw [LinearMap.range_zero, finrank_bot]
      have h4 : (C.sc' 0 0 1).g = 0 := hd0
      have h6 := (ShortComplex.homologyMapIso
        (C.isoSc' 0 0 1 (by simp) (by simp))).toLinearEquiv.finrank_eq
      have h7 : LinearMap.ker Ψ = ⊥ := by
        refine eq_bot_iff.mpr fun f hf => Subtype.ext (funext fun τ => ?_)
        by_cases hτ : τ = ∅
        · subst hτ
          obtain ⟨n, hn⟩ := (hq (f.1 ∅)).mp hf
          have h8 := f.2.2 ∅
          rw [hn, map_sum] at h8
          simp only [G.proj_smul_zero, sum_const_zero] at h8
          exact hn.trans h8.symm
        · exact f.2.1 τ (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hτ); omega)
      rw [h3, add_zero, h4] at h1
      rw [h7, finrank_bot, zero_add]
      exact h6.trans (h1.trans (congrArg (_ + ·) hr)).symm
    · have : FiniteDimensional k (C.sc' p (p + 1) (p + 2)).X₂ := hX
      have h1 := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range
        (C.sc' p (p + 1) (p + 2))
      have h4 : (C.sc' p (p + 1) (p + 2)).g = 0 := hd0
      have h5 : (C.sc' p (p + 1) (p + 2)).f = ModuleCat.ofHom (strandDiff G (p + 1) p) :=
        strand_d G (p + 1) p
      have h6 := (ShortComplex.homologyMapIso
        (C.isoSc' p (p + 1) (p + 2) (by simp) (by simp))).toLinearEquiv.finrank_eq
      have h7 : LinearMap.ker Ψ = LinearMap.range (strandDiff G (p + 1) p) := by
        apply le_antisymm
        · intro f hf
          obtain ⟨n, hn⟩ := (hq (f.1 ∅)).mp hf
          refine ⟨⟨fun τ => ∑ i, if τ = {i} then G.proj p (n i) else 0, fun τ hτ => ?_,
            fun τ => ?_⟩, Subtype.ext (funext fun τ => ?_)⟩
          · refine sum_eq_zero fun i _ => ite_eq_right ?_
            rintro rfl
            rw [card_singleton] at hτ
            omega
          · dsimp only
            rw [map_sum]
            refine sum_congr rfl fun i _ => ?_
            split_ifs
            · exact G.proj_proj _ _
            · exact map_zero _
          · by_cases hτ : τ = ∅
            · subst hτ
              refine (hbd _).trans ?_
              rw [← f.2.2 ∅, hn, map_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [G.proj_smul_succ]
              refine congrArg (x i • ·) (Eq.trans (show _ = ∑ j,
                if ({i} : Finset (Fin d)) = {j} then G.proj p (n j) else 0 from rfl) ?_)
              rw [sum_eq_single i (fun j _ hj => ite_eq_right fun h =>
                hj (singleton_injective h).symm) (fun h => absurd (mem_univ i) h), ite_eq_left rfl]
            · have h8 : τ.card + (p + 1) ≠ p + 1 := by
                have := card_pos.mpr (nonempty_iff_ne_empty.mpr hτ)
                omega
              exact ((strandDiff G (p + 1) p _).2.1 τ h8).trans (f.2.1 τ h8).symm
        · rintro _ ⟨g, rfl⟩
          exact (hq _).mpr ⟨fun i => g.1 {i}, hbd g.1⟩
      rw [h4, h5] at h1
      rw [h7, add_comm]
      have h8 := h1.trans (congrArg (_ + _ + ·) hr)
      rw [add_zero] at h8
      exact (congrArg (· + _) h6).trans h8.symm
  change _ = Module.finrank k (C.X s) at h0
  change Module.finrank k (C.homology s) = _
  omega

/-! ### Exactness and maps -/

/-- The homology at `M_p` vanishes for `p < s` if the Koszul homology vanishes in positive
degrees. -/
theorem isZero_strand_homology (G : PieceProj k x M)
    (hM : ∀ j, koszulCycles x M (j + 1) ≤ koszulBoundaries x M (j + 1)) {s p : ℕ} (hp : p < s) :
    IsZero ((strand G s).homology p) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  have hcyc : ∀ f ∈ strandPiece G s p, koszulBoundary x M f = 0 →
      ∃ g ∈ koszulChains A M (s - p + 1), koszulBoundary x M g = f := by
    intro f hf hf0
    obtain ⟨j, hj⟩ : ∃ j, s - p = j + 1 := ⟨s - p - 1, by omega⟩
    rw [hj]
    exact hM j ⟨fun τ hτ => hf.1 τ (by omega), hf0⟩
  rcases p with _ | p
  · rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro f hf
    refine ⟨0, ?_⟩
    rw [map_zero]
    have hf' : ((strand G s).d 0 (0 + 1)).hom f = 0 := hf
    rw [strand_d] at hf'
    obtain ⟨g, -, hg⟩ := hcyc _ f.2 (congrArg Subtype.val hf')
    refine Subtype.ext (funext fun τ => ?_)
    have h1 := f.2.2 τ
    rw [← congrFun hg τ, G.proj_koszulBoundary_zero, congrFun hg τ] at h1
    exact h1
  · rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro f hf
    have hf' : ((strand G s).d (p + 1) (p + 1 + 1)).hom f = 0 := hf
    rw [strand_d] at hf'
    obtain ⟨g, hg, hgf⟩ := hcyc _ f.2 (congrArg Subtype.val hf')
    refine ⟨⟨fun τ => G.proj p (g τ), fun τ hτ => ?_, fun τ => G.proj_proj _ _⟩, ?_⟩
    · dsimp only
      rw [hg τ (by omega), map_zero]
    · change ((strand G s).d p (p + 1)).hom _ = f
      rw [strand_d]
      refine Subtype.ext (funext fun τ => ?_)
      refine (G.proj_koszulBoundary_succ p g τ).symm.trans ?_
      rw [congrFun hgf τ]
      exact f.2.2 τ

/-- A linear map is compatible with the projections. -/
def IsPieceMap (G : PieceProj k x M) (H : PieceProj k x N) (φ : M →ₗ[A] N) : Prop :=
  ∀ p m, φ (G.proj p m) = H.proj p (φ m)

/-- The map of the parts of the strands. -/
def strandPieceMap {G : PieceProj k x M} {H : PieceProj k x N} {φ : M →ₗ[A] N}
    (hφ : IsPieceMap G H φ) (s p : ℕ) : strandPiece G s p →ₗ[k] strandPiece H s p :=
  ((φ.restrictScalars k).compLeft (Finset (Fin d))).restrict fun f hf =>
    ⟨fun τ hτ => (congrArg φ (hf.1 τ hτ)).trans (map_zero φ),
      fun τ => (hφ p (f τ)).symm.trans (congrArg φ (hf.2 τ))⟩

/-- The map of the strands. -/
def strandMap {G : PieceProj k x M} {H : PieceProj k x N} {φ : M →ₗ[A] N}
    (hφ : IsPieceMap G H φ) (s : ℕ) : strand G s ⟶ strand H s :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (strandPieceMap hφ s p)) fun p => by
    rw [strand_d, strand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun τ => ?_))
    change koszulBoundary x N (fun ρ => φ (f.1 ρ)) τ = φ (koszulBoundary x M f.1 τ)
    simp only [koszulBoundary_apply, map_sum, map_smul]

/-- A short exact sequence of graded modules gives short exact sequences of the strands. -/
theorem shortExact_strand {G : PieceProj k x M} {H : PieceProj k x N} {I : PieceProj k x P}
    {φ : M →ₗ[A] N} {ψ : N →ₗ[A] P} (hφ : IsPieceMap G H φ) (hψ : IsPieceMap H I ψ)
    (hinj : Function.Injective φ) (hex : Function.Exact φ ψ) (hsurj : Function.Surjective ψ)
    (s : ℕ) :
    ∃ w, (ShortComplex.mk (strandMap hφ s) (strandMap hψ s) w).ShortExact := by
  have w : strandMap hφ s ≫ strandMap hψ s = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun τ => ?_))
    exact (hex _).mpr ⟨f.1 τ, rfl⟩
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p => ?_⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro f hf
    have hf' : ∀ τ, ψ (f.1 τ) = 0 := fun τ => congrFun (congrArg Subtype.val hf) τ
    choose g hg using fun τ => (hex _).mp (hf' τ)
    have hgp : ∀ τ, φ (G.proj p (g τ)) = f.1 τ := fun τ => by
      rw [hφ, hg]
      exact f.2.2 τ
    refine ⟨⟨fun τ => G.proj p (g τ), fun τ hτ => hinj ?_, fun τ => G.proj_proj _ _⟩,
      Subtype.ext (funext hgp)⟩
    rw [hgp, f.2.1 τ hτ, map_zero]
  · rw [ModuleCat.mono_iff_injective]
    intro f g hfg
    exact Subtype.ext (funext fun τ => hinj (congrFun (congrArg Subtype.val hfg) τ))
  · rw [ModuleCat.epi_iff_surjective]
    intro f
    choose g hg using fun τ => hsurj (f.1 τ)
    have hgp : ∀ τ, ψ (H.proj p (g τ)) = f.1 τ := fun τ => by
      rw [hψ, hg]
      exact f.2.2 τ
    refine ⟨⟨fun τ => if τ.card + p = s then H.proj p (g τ) else 0, fun τ hτ => ite_eq_right hτ,
      fun τ => ?_⟩, Subtype.ext (funext fun τ => ?_)⟩
    · dsimp only
      split_ifs
      · exact H.proj_proj _ _
      · exact map_zero _
    · change ψ (if τ.card + p = s then H.proj p (g τ) else 0) = f.1 τ
      split_ifs with h
      · exact hgp τ
      · rw [map_zero, f.2.1 τ h]

/-- The projections of a submodule. -/
def PieceProj.restrict (G : PieceProj k x M) (U : Submodule A M)
    (hU : ∀ p, ∀ m ∈ U, G.proj p m ∈ U) : PieceProj k x U where
  proj p := (G.proj p).restrict (p := U.restrictScalars k) (q := U.restrictScalars k) (hU p)
  proj_proj p m := Subtype.ext (G.proj_proj p m)
  proj_smul_succ i p m := Subtype.ext (G.proj_smul_succ i p m)
  proj_smul_zero i m := Subtype.ext (G.proj_smul_zero i m)

theorem isPieceMap_subtype (G : PieceProj k x M) (U : Submodule A M)
    (hU : ∀ p, ∀ m ∈ U, G.proj p m ∈ U) : IsPieceMap (G.restrict U hU) G U.subtype :=
  fun _ _ => rfl

/-! ### One step -/

section Step

variable {GQ : PieceProj k x Q} {GP : PieceProj k x P} {GN : PieceProj k x N}
  {φ : Q →ₗ[A] P} {ψ : P →ₗ[A] N}

omit [IsScalarTower k A P] in
/-- The homology of a strand of `Q` at `M_0`, if `Q → P` has a kernel `Z` that is concentrated in
degree `0` and annihilated by the `x_i`, and the Koszul homology of `P` vanishes in positive
degrees. -/
theorem strand_homology_zero (hφ : IsPieceMap GQ GP φ)
    (hP : ∀ j, koszulCycles x P (j + 1) ≤ koszulBoundaries x P (j + 1))
    (hx : ∀ i, ∀ z ∈ LinearMap.ker φ, x i • z = 0) (hz : ∀ z ∈ LinearMap.ker φ, GQ.proj 0 z = z)
    [Module.Finite k (GQ.piece 0)] {s : ℕ} (hs : 0 < s) :
    Module.finrank k ((strand GQ s).homology 0) =
      d.choose s * Module.finrank k (LinearMap.ker φ) := by
  -- The homology is the kernel of the differential.
  let C := strand GQ s
  have : Module.Finite k (strandPiece GQ s 0) := finite_strandPiece GQ s 0
  have : Module.Finite k ((LinearMap.ker φ).restrictScalars k) :=
    Submodule.finiteDimensional_of_le (S₂ := GQ.piece 0) fun z h => GQ.mem_piece.mpr (hz z h)
  have : Module.Finite k (LinearMap.ker φ) := this
  have : Module.Finite k (C.X 0) := finite_strandPiece GQ s 0
  have h1 : Module.finrank k (C.homology 0) =
      Module.finrank k (LinearMap.ker (strandDiff GQ s 0)) := by
    have : FiniteDimensional k (C.sc' 0 0 1).X₂ := inferInstanceAs (Module.Finite k (C.X 0))
    have h1 := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range
      (C.sc' 0 0 1)
    have h2 : (C.sc' 0 0 1).f = 0 := C.shape _ _ (by simp)
    have h3 : Module.finrank k (LinearMap.range (C.sc' 0 0 1).f.hom) = 0 := by
      rw [h2]
      change Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) = 0
      rw [LinearMap.range_zero, finrank_bot]
    have h4 : (C.sc' 0 0 1).g = ModuleCat.ofHom (strandDiff GQ s 0) := strand_d GQ s 0
    have h5 := (strandDiff GQ s 0).finrank_range_add_finrank_ker
    have h6 := (ShortComplex.homologyMapIso
      (C.isoSc' 0 0 1 (by simp) (by simp))).toLinearEquiv.finrank_eq
    rw [h3, add_zero, h4] at h1
    change Module.finrank k (strandPiece GQ s 0) = _ + Module.finrank k
      (LinearMap.range (strandDiff GQ s 0)) at h1
    change Module.finrank k (C.homology 0) = _ at h6
    omega
  -- The kernel consists of the functions with values in the kernel of `φ`.
  have hcyc : ∀ f ∈ strandPiece GQ s 0, koszulBoundary x Q f = 0 → ∀ τ, φ (f τ) = 0 := by
    intro f hf hf0
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    obtain ⟨g, -, hg⟩ := hP j (x := fun τ => φ (f τ))
      ⟨fun τ hτ => (congrArg φ (hf.1 τ hτ)).trans (map_zero φ), funext fun τ => by
        have h2 := congrArg φ (congrFun hf0 τ)
        rw [koszulBoundary_apply] at h2 ⊢
        simp only [map_sum, map_smul, Pi.zero_apply, map_zero] at h2
        exact h2⟩
    intro τ
    have h3 := congrArg φ (hf.2 τ)
    rw [hφ, ← congrFun hg τ, GP.proj_koszulBoundary_zero, congrFun hg τ] at h3
    exact h3.symm
  let e : LinearMap.ker (strandDiff GQ s 0) ≃ₗ[k]
      ({τ : Finset (Fin d) // τ.card + 0 = s} → LinearMap.ker φ) :=
    { toFun := fun f τ => ⟨f.1.1 τ.1, hcyc _ f.1.2 (congrArg Subtype.val f.2) _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨⟨fun τ => if h : τ.card + 0 = s then (g ⟨τ, h⟩ : Q) else 0,
        fun τ h => dite_eq_right h, fun τ => by
          dsimp only
          split_ifs with h
          · exact hz _ (g ⟨τ, h⟩).2
          · exact map_zero _⟩, Subtype.ext (funext fun τ => by
          refine (koszulBoundary_apply x _ τ).trans (sum_eq_zero fun v _ => ?_)
          rw [mul_smul]
          have : x v •
              (if h : (insert v τ).card + 0 = s then (g ⟨insert v τ, h⟩ : Q) else 0) = 0 := by
            split_ifs with h
            · exact hx v _ (g ⟨insert v τ, h⟩).2
            · exact smul_zero _
          exact (congrArg _ this).trans (smul_zero _))⟩
      left_inv := fun f => Subtype.ext <| Subtype.ext <| funext fun τ => by
        dsimp only
        split_ifs with h
        · rfl
        · exact (f.1.2.1 τ h).symm
      right_inv := fun g => funext fun τ => Subtype.ext (by simp [τ.2]) }
  rw [h1, e.finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
    card_subtype_card_add (Nat.zero_le s), smul_eq_mul, Nat.sub_zero]

omit [IsScalarTower k A P] in
/-- A graded module that is concentrated in degree `0` contributes only at `M_0`. -/
theorem isZero_strand_ker_homology (hφ : IsPieceMap GQ GP φ)
    (hz' : ∀ p, ∀ z ∈ LinearMap.ker φ, GQ.proj (p + 1) z = 0) (s q : ℕ) :
    IsZero ((strand (GQ.restrict (LinearMap.ker φ) fun p z hz => by
      rw [LinearMap.mem_ker, hφ, LinearMap.mem_ker.mp hz, map_zero]) s).homology (q + 1)) := by
  refine (HomologicalComplex.ExactAt.of_isZero ?_).isZero_homology
  refine ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 fun f => ?_)
  refine Subtype.ext (funext fun τ => ?_)
  have h3 := f.2.2 τ
  exact h3.symm.trans (Subtype.ext (hz' q _ (f.1 τ).2))

variable (hφ : IsPieceMap GQ GP φ) (hψ : IsPieceMap GP GN ψ) (hex : Function.Exact φ ψ)
  (hsurj : Function.Surjective ψ)
  (hP : ∀ j, koszulCycles x P (j + 1) ≤ koszulBoundaries x P (j + 1))
  (hz' : ∀ p, ∀ z ∈ LinearMap.ker φ, GQ.proj (p + 1) z = 0)

include hφ hψ hex hsurj

theorem exists_strand_sequences (s : ℕ) :
    ∃ (I : CochainComplex (ModuleCat.{v} k) ℕ)
      (f₁ : strand (GQ.restrict (LinearMap.ker φ) fun p z hz => by
        rw [LinearMap.mem_ker, hφ, LinearMap.mem_ker.mp hz, map_zero]) s ⟶ strand GQ s)
      (g₁ : strand GQ s ⟶ I) (f₂ : I ⟶ strand GP s) (g₂ : strand GP s ⟶ strand GN s) (w₁ : _)
      (w₂ : _), (ShortComplex.mk f₁ g₁ w₁).ShortExact ∧ (ShortComplex.mk f₂ g₂ w₂).ShortExact := by
  let GI : PieceProj k x (LinearMap.range φ) := GP.restrict (LinearMap.range φ) (by
    rintro p _ ⟨m, rfl⟩
    exact ⟨GQ.proj p m, hφ p m⟩)
  have h1 : IsPieceMap GQ GI φ.rangeRestrict := fun p m => Subtype.ext (hφ p m)
  obtain ⟨w₁, hw₁⟩ := shortExact_strand (isPieceMap_subtype GQ (LinearMap.ker φ) fun p z hz => by
    rw [LinearMap.mem_ker, hφ, LinearMap.mem_ker.mp hz, map_zero]) h1 Subtype.val_injective
    (fun m => ⟨fun h => ⟨⟨m, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext (hy ▸ y.2)⟩)
    φ.surjective_rangeRestrict s
  obtain ⟨w₂, hw₂⟩ := shortExact_strand (isPieceMap_subtype GP (LinearMap.range φ) (by
    rintro p _ ⟨m, rfl⟩
    exact ⟨GQ.proj p m, hφ p m⟩)) hψ Subtype.val_injective (fun m => by
      rw [hex m]
      exact ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩) hsurj s
  exact ⟨_, _, _, _, _, w₁, w₂, hw₁, hw₂⟩

include hP hz'

/-- The homology of the strands of `Q` at `M_{p+1}` is that of the strands of `N` at `M_p`, if
`p + 1 < s`. -/
theorem strand_homology_succ {s p : ℕ} (hp : p + 1 < s) :
    Module.finrank k ((strand GQ s).homology (p + 1)) =
      Module.finrank k ((strand GN s).homology p) := by
  obtain ⟨I, f₁, g₁, f₂, g₂, w₁, w₂, h₁, h₂⟩ := exists_strand_sequences hφ hψ hex hsurj s
  have hZ := isZero_strand_ker_homology hφ hz' s
  have hi₁ : IsIso (HomologicalComplex.homologyMap g₁ (p + 1)) := by
    have hm : Mono (HomologicalComplex.homologyMap g₁ (p + 1)) :=
      (h₁.homology_exact₂ (p + 1)).mono_g ((hZ p).eq_of_src _ _)
    have he : Epi (HomologicalComplex.homologyMap g₁ (p + 1)) :=
      (h₁.homology_exact₃ (p + 1) (p + 2) (by simp)).epi_f ((hZ (p + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hi₂ : IsIso (h₂.δ p (p + 1) rfl) :=
    h₂.isIso_δ _ _ _ (isZero_strand_homology GP hP (Nat.lt_of_succ_lt hp))
      (isZero_strand_homology GP hP hp)
  exact (asIso (HomologicalComplex.homologyMap g₁ (p + 1))).toLinearEquiv.finrank_eq.trans
    (asIso (h₂.δ p (p + 1) rfl)).toLinearEquiv.finrank_eq.symm

/-- The homology of the strand of degree `p + 1` of `N` at `M_p` is at most that of the strand of
`Q` at `M_{p+1}`. -/
theorem finrank_strand_homology_le (p : ℕ) [Module.Finite k (GQ.piece (p + 1))] :
    Module.finrank k ((strand GN (p + 1)).homology p) ≤
      Module.finrank k ((strand GQ (p + 1)).homology (p + 1)) := by
  obtain ⟨I, f₁, g₁, f₂, g₂, w₁, w₂, h₁, h₂⟩ := exists_strand_sequences hφ hψ hex hsurj (p + 1)
  have he : Epi (HomologicalComplex.homologyMap g₁ (p + 1)) :=
    (h₁.homology_exact₃ (p + 1) (p + 2) (by simp)).epi_f
      ((isZero_strand_ker_homology hφ hz' (p + 1) (p + 1)).eq_of_tgt _ _)
  have hm : Mono (h₂.δ p (p + 1) rfl) :=
    h₂.mono_δ _ _ _ (isZero_strand_homology GP hP (Nat.lt_succ_self p))
  have : FiniteDimensional k ((strand GQ (p + 1)).sc (p + 1)).X₂ :=
    finite_strandPiece GQ (p + 1) (p + 1)
  have hfin : Module.Finite k ((strand GQ (p + 1)).homology (p + 1)) :=
    DifferentialGeometry.Topology.Homology.Algebra.finiteDimensional_homology _
  have hs := (ModuleCat.epi_iff_surjective _).mp he
  have : Module.Finite k (I.homology (p + 1)) := Module.Finite.of_surjective
    (HomologicalComplex.homologyMap g₁ (p + 1)).hom hs
  exact (LinearMap.finrank_le_finrank_of_injective
    (f := (h₂.δ p (p + 1) rfl).hom) ((ModuleCat.mono_iff_injective _).mp hm)).trans
    (LinearMap.finrank_le_finrank_of_surjective
      (f := (HomologicalComplex.homologyMap g₁ (p + 1)).hom) hs)

end Step

end TopComb.FaceRingLocalCohomology

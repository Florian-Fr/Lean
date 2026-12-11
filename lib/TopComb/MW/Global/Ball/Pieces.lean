module

public import TopComb.RegNbhd.Triangulate
public import TopComb.PLTop.Star
public import TopComb.PLTop.PolyBasic
public import TopComb.PL.StrongGP

@[expose] public section

/-!
# Polyhedral bookkeeping for the Ball Lemma (Ball package, B2)

The cones of the Ball Lemma are built over the `r`-fold set and over its images. The wedge
functions (`ConeFn.lean`) need these sets as finite unions of simplices. This file provides that,
without projections or images of polyhedra:

* `TopComb.MW.coinSet_eq_of_strongGP`: in the metastable range a strongly general position map has no
  `(r+1)`-fold points, so a point of the `r`-fold set `coinSet f σ` has no further preimage;
  hence `TopComb.MW.injOn_eval_coinSet`: each projection `x ↦ x i` is injective on `coinSet f σ`.
* `TopComb.MW.exists_simplices_coinSet`: `coinSet f σ` is a finite union of geometric simplices. It is
  the union of the compact convex polyhedra `coinPiece` (one per tuple of affine pieces of `f`),
  each triangulated by `RegNbhd.exists_triangulation`.
* `TopComb.MW.AffineIndependent.map_of_injOn`: an affine map injective on the convex hull of an
  affinely independent set keeps it affinely independent.
* `TopComb.MW.exists_refine_affine`: refine a finite union of simplices in `|K|` so that a map PL on
  `|K|` is affine on every piece.
-/

noncomputable section

open Set Finset Module TopComb

namespace TopComb.MW

/-! ### Convex polyhedra -/

section Polyhedra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite intersection of convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_iInter {ι : Type*} [Finite ι] {s : ι → Set X}
    (h : ∀ i, TauCeti.IsConvexPolyhedron (s i)) : TauCeti.IsConvexPolyhedron (⋂ i, s i) := by
  have h' : ∀ i, ∃ (n : ℕ) (g : Fin n → (X →ᴬ[ℝ] ℝ)), s i = {x | ∀ j, g j x ≤ 0} := fun i =>
    TauCeti.isConvexPolyhedron_iff.1 (h i)
  choose n g hg using h'
  have : (⋂ i, s i) = {x | ∀ p : Σ i, Fin (n i), g p.1 p.2 x ≤ 0} := by
    ext x
    simp only [mem_iInter, hg, mem_ofPred_eq, Sigma.forall]
  rw [this]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The locus where two affine maps agree is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_eq [FiniteDimensional ℝ X] {d : ℕ}
    (A B : X →ᵃ[ℝ] (Fin d → ℝ)) : TauCeti.IsConvexPolyhedron {x | A x = B x} := by
  set φ : Fin d → X →ᵃ[ℝ] ℝ := fun c => (LinearMap.proj c : (Fin d → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp
    (A - B)
  set ψ : Fin d × Bool → X →ᴬ[ℝ] ℝ := fun p =>
    if p.2 then ⟨φ p.1, (φ p.1).continuous_of_finiteDimensional⟩
    else ⟨-φ p.1, (-φ p.1).continuous_of_finiteDimensional⟩
  have : {x | A x = B x} = {x | ∀ p, ψ p x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, Prod.forall, Bool.forall_bool, ψ]
    simp only [Bool.false_eq_true, ite_false, ite_true, ContinuousAffineMap.coe_mk,
      FunLike.coe_neg, Pi.neg_apply, neg_nonpos, φ, AffineMap.coe_comp,
      Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
      LinearMap.coe_proj, Function.eval]
    constructor
    · intro h c
      rw [h, sub_self]
      exact ⟨le_rfl, le_rfl⟩
    · intro h
      funext c
      have := h c
      linarith [this.1, this.2]
  rw [this]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

end Polyhedra

variable {N d r : ℕ}

/-! ### No `(r+1)`-fold points -/

/-- **No `(r+1)`-fold points.** If `f` is strongly in general position, all faces have at most
`k + 1` vertices and `(r+1) k < r d`, a point of the `r`-fold set has no further preimage. -/
theorem coinSet_eq_of_strongGP {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hgp : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k < r * d) {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces)
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ coinSet f σ) {y : Fin (N + 1) → ℝ}
    (hy : y ∈ K.space) (i₀ : Fin r) (hfy : f y = f (x i₀)) : ∃ i, y = x i := by
  by_contra hne
  push Not at hne
  set ρ : Fin (r + 1) → Finset (Fin (N + 1)) := Fin.cons (supp y) σ
  set z : Fin (r + 1) → Fin (N + 1) → ℝ := Fin.cons y x
  have hρ : ∀ j, ρ j ∈ K.faces := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hy.2.2
    · simpa [ρ] using hσ i
  have hz : z ∈ coinSet f ρ := by
    refine ⟨fun j => ?_, fun j l hjl => ?_, fun j l => ?_⟩
    · induction j using Fin.cases with
      | zero => exact mem_face_supp ⟨hy.1, hy.2.1⟩
      | succ i => simpa [z, ρ] using hx.1 i
    · induction j using Fin.cases with
      | zero => induction l using Fin.cases with
        | zero => rfl
        | succ l => exact absurd (by simpa [z] using hjl) (hne l)
      | succ i => induction l using Fin.cases with
        | zero => exact absurd (by simpa [z] using hjl.symm) (hne i)
        | succ l => exact congrArg Fin.succ (hx.2.1 (by simpa [z] using hjl))
    · have hval : ∀ j, f (z j) = f (x i₀) := fun j => by
        induction j using Fin.cases with
        | zero => simpa [z] using hfy
        | succ i => simpa [z] using hx.2.2 _ i₀
      rw [hval, hval]
  have hr : 2 ≤ r + 1 := by have := i₀.2; omega
  have hdim := hgp (r + 1) ρ hr hρ
  have hneg : ∑ j, ((#(ρ j) : ℤ) - 1) - ((r + 1 : ℕ) - 1 : ℤ) * d < 0 := by
    have hsum : ∑ j, ((#(ρ j) : ℤ) - 1) ≤ (r + 1) * k := by
      calc ∑ j, ((#(ρ j) : ℤ) - 1) ≤ ∑ _j : Fin (r + 1), (k : ℤ) :=
            Finset.sum_le_sum fun j _ => by have := hk _ (hρ j); omega
        _ = (r + 1) * k := by simp
    have : ((r + 1) * k : ℤ) < r * d := by exact_mod_cast hrange
    push_cast
    linarith
  have hempty := hdim.eq_empty hneg
  rw [hempty] at hz
  exact hz

/-- Each projection is injective on the `r`-fold set of a strongly general position map in the
metastable range. -/
theorem injOn_eval_coinSet {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hgp : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k < r * d) {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces)
    (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j)) (i : Fin r) :
    InjOn (fun x : Fin r → Fin (N + 1) → ℝ => x i) (coinSet f σ) := by
  intro x hx x' hx' hxx'
  funext j
  have hmem : x' j ∈ K.space := face_subset_space (hσ j) (hx'.1 j)
  have hfj : f (x' j) = f (x i) := by
    rw [hx'.2.2 j i]
    exact congrArg f hxx'.symm
  obtain ⟨l, hl⟩ := coinSet_eq_of_strongGP hgp hk hrange hσ hx hmem i hfj
  by_cases hjl : j = l
  · subst hjl
    exact hl.symm
  · exact absurd hl (ne_of_mem_face_of_disjoint (hdisj hjl) (hx'.1 j) (hx.1 l))

/-! ### The `r`-fold set as a finite union of simplices -/

/-- A piece of the `r`-fold set: tuples with `x j` in the face `σ j` and in the cell `conv (P j)`,
on which the affine pieces `g j` agree. -/
def coinPiece (σ : Fin r → Finset (Fin (N + 1))) (P : Fin r → Finset (Fin (N + 1) → ℝ))
    (g : Fin r → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | (∀ j, x j ∈ convexHull ℝ (P j : Set (Fin (N + 1) → ℝ)) ∧ x j ∈ face (σ j)) ∧
    ∀ j l, g j (x j) = g l (x l)}

theorem isConvexPolyhedron_coinPiece (σ : Fin r → Finset (Fin (N + 1)))
    {P : Fin r → Finset (Fin (N + 1) → ℝ)}
    (hP : ∀ j, AffineIndependent ℝ ((↑) : P j → Fin (N + 1) → ℝ))
    (g : Fin r → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    TauCeti.IsConvexPolyhedron (coinPiece σ P g) := by
  set π : Fin r → (Fin r → Fin (N + 1) → ℝ) →ᴬ[ℝ] (Fin (N + 1) → ℝ) := fun j =>
    (ContinuousLinearMap.proj j).toContinuousAffineMap
  have h1 : ∀ j, TauCeti.IsConvexPolyhedron
      ((π j) ⁻¹' (convexHull ℝ (P j : Set (Fin (N + 1) → ℝ)) ∩ face (σ j))) := fun j =>
    (((hP j).isConvexPolyhedron_convexHull).inter (isConvexPolyhedron_face (σ j))).preimage _
  have h2 : ∀ jl : Fin r × Fin r, TauCeti.IsConvexPolyhedron
      {x : Fin r → Fin (N + 1) → ℝ | ((g jl.1).comp (π jl.1).toAffineMap) x =
        ((g jl.2).comp (π jl.2).toAffineMap) x} := fun jl => isConvexPolyhedron_setOf_eq _ _
  have : coinPiece σ P g = (⋂ j, (π j) ⁻¹' (convexHull ℝ (P j : Set (Fin (N + 1) → ℝ)) ∩
      face (σ j))) ∩ ⋂ jl : Fin r × Fin r, {x : Fin r → Fin (N + 1) → ℝ |
        ((g jl.1).comp (π jl.1).toAffineMap) x = ((g jl.2).comp (π jl.2).toAffineMap) x} := by
    ext x
    simp [coinPiece, π, Prod.forall]
  rw [this]
  exact (isConvexPolyhedron_iInter h1).inter (isConvexPolyhedron_iInter h2)

/-- **The `r`-fold set is a finite union of simplices.** -/
theorem exists_simplices_coinSet {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) (σ : Fin r → Finset (Fin (N + 1))) (hσ : ∀ i, σ i ∈ K.faces)
    (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j)) :
    ∃ T : Finset (Finset (Fin r → Fin (N + 1) → ℝ)),
      (∀ s ∈ T, AffineIndependent ℝ ((↑) : s → Fin r → Fin (N + 1) → ℝ)) ∧
      coinSet f σ = ⋃ s ∈ T, convexHull ℝ (s : Set (Fin r → Fin (N + 1) → ℝ)) := by
  classical
  obtain ⟨T₀, hind, hcov, haff⟩ := hf
  choose! g hg using haff
  -- one piece per tuple of cells
  set W : (Fin r → T₀) → Set (Fin r → Fin (N + 1) → ℝ) := fun P =>
    coinPiece σ (fun j => (P j : Finset (Fin (N + 1) → ℝ))) fun j => g (P j)
  have hWpoly : ∀ P, TauCeti.IsConvexPolyhedron (W P) := fun P =>
    isConvexPolyhedron_coinPiece σ (fun j => hind _ (P j).2) _
  have hWc : ∀ P, IsCompact (W P) := fun P =>
    (isCompact_univ_pi fun j => by
      rw [face_eq_convexHull]
      exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((σ j).finite_toSet.image _)).of_isClosed_subset (hWpoly P).isClosed
      fun x hx j _ => (hx.1 j).2
  have hWeq : coinSet f σ = ⋃ P, W P := by
    ext x
    constructor
    · intro hx
      have hcell : ∀ j, ∃ P : T₀,
          x j ∈ convexHull ℝ ((P.1 : Finset (Fin (N + 1) → ℝ)) : Set (Fin (N + 1) → ℝ)) :=
        fun j => by
          have : x j ∈ K.space := face_subset_space (hσ j) (hx.1 j)
          rw [← hcov] at this
          obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 this
          exact ⟨⟨P, hP⟩, hxP⟩
      choose P hP using hcell
      refine mem_iUnion.2 ⟨P, fun j => ⟨hP j, hx.1 j⟩, fun j l => ?_⟩
      rw [← hg _ (P j).2 (hP j), ← hg _ (P l).2 (hP l)]
      exact hx.2.2 j l
    · intro hx
      obtain ⟨P, hxP⟩ := mem_iUnion.1 hx
      refine ⟨fun j => (hxP.1 j).2, fun j l hjl => ?_, fun j l => ?_⟩
      · by_contra hne
        exact ne_of_mem_face_of_disjoint (hdisj hne) (hxP.1 j).2 (hxP.1 l).2 hjl
      · rw [hg _ (P j).2 (hxP.1 j).1, hg _ (P l).2 (hxP.1 l).1]
        exact hxP.2 j l
  -- triangulate each piece
  have htri : ∀ P, ∃ L : Geometry.SimplicialComplex ℝ (Fin r → Fin (N + 1) → ℝ),
      L.faces.Finite ∧ L.space = W P := fun P => by
    obtain ⟨L, hLf, hLs, -⟩ := RegNbhd.exists_triangulation (hWc P) (hWpoly P)
      (ι := Empty) (fun e => e.elim) fun e => e.elim
    exact ⟨L, hLf, hLs⟩
  choose L hLf hLs using htri
  refine ⟨Finset.univ.biUnion fun P => (hLf P).toFinset, fun s hs => ?_, ?_⟩
  · obtain ⟨P, -, hsP⟩ := Finset.mem_biUnion.1 hs
    exact (L P).indep ((hLf P).mem_toFinset.1 hsP)
  · rw [hWeq]
    ext x
    simp only [mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      exists_prop]
    constructor
    · rintro ⟨P, hx⟩
      rw [← hLs P, Geometry.SimplicialComplex.space, mem_iUnion₂] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      exact ⟨s, ⟨P, hs⟩, hxs⟩
    · rintro ⟨s, ⟨P, hs⟩, hxs⟩
      refine ⟨P, ?_⟩
      rw [← hLs P, Geometry.SimplicialComplex.space, mem_iUnion₂]
      exact ⟨s, hs, hxs⟩

/-! ### Affine images of simplices -/

/-- **Affine images of simplices.** An affine map injective on the convex hull of an affinely
independent set keeps it affinely independent. -/
theorem AffineIndependent.map_of_injOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (A : E →ᵃ[ℝ] F) (hA : InjOn A (convexHull ℝ (s : Set E))) :
    AffineIndependent ℝ (fun v : s => A v) := by
  classical
  rw [affineIndependent_iff_of_fintype] at hs ⊢
  intro w hw hAw
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hAw
  -- the positive and negative parts of `w`
  set wp : s → ℝ := fun v => max (w v) 0
  set wn : s → ℝ := fun v => max (-w v) 0
  have hwpn : ∀ v, w v = wp v - wn v := fun v => by
    simp only [wp, wn]
    rcases le_total 0 (w v) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have hsum : ∑ v, wp v = ∑ v, wn v := by
    have : ∑ v, (wp v - wn v) = 0 := by simpa [← hwpn] using hw
    rw [Finset.sum_sub_distrib] at this
    linarith
  set c := ∑ v, wp v
  by_cases hc : c = 0
  · -- then `w = 0`
    intro v
    have h1 : wp v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).1 hc v
      (Finset.mem_univ v)
    have h2 : wn v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).1
      (hsum.symm.trans hc) v (Finset.mem_univ v)
    rw [hwpn, h1, h2, sub_zero]
  have hcpos : 0 < c := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => le_max_right _ _) (Ne.symm hc)
  -- the two points `p = ∑ (wp/c) v`, `p' = ∑ (wn/c) v` of the hull have the same image
  set p : E := ∑ v, (wp v / c) • (v : E)
  set p' : E := ∑ v, (wn v / c) • (v : E)
  have hconv : ∀ u : s → ℝ, (∀ v, 0 ≤ u v) → ∑ v, u v = c →
      ∑ v, (u v / c) • (v : E) ∈ convexHull ℝ (s : Set E) := fun u hu0 hu1 =>
    (convex_convexHull ℝ _).sum_mem (fun v _ => div_nonneg (hu0 v) hcpos.le)
      (by rw [← Finset.sum_div, hu1, div_self hc]) fun v _ => subset_convexHull ℝ _ v.2
  have hpm := hconv wp (fun v => le_max_right _ _) rfl
  have hpm' := hconv wn (fun v => le_max_right _ _) hsum.symm
  have hAeq : A p = A p' := by
    have hlin : ∀ u : s → ℝ, ∑ v, u v = c → A (∑ v, (u v / c) • (v : E)) =
        ∑ v, (u v / c) • A v := fun u hu => by
      have hw1 : ∑ v, u v / c = 1 := by rw [← Finset.sum_div, hu, div_self hc]
      have := Finset.map_affineCombination (s := Finset.univ) (p := ((↑) : s → E))
        (w := fun v => u v / c) hw1 A
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1] at this
      exact this
    rw [hlin wp rfl, hlin wn hsum.symm]
    have hdiff : ∑ v, (wp v / c) • A v - ∑ v, (wn v / c) • A v = c⁻¹ • ∑ v, w v • A v := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hwpn v, ← sub_smul, smul_smul, div_sub_div_same, div_eq_inv_mul]
    have : c⁻¹ • ∑ v, w v • A v = 0 := by
      have hA0 : ∑ v, w v • A v = 0 := by simpa using hAw
      rw [hA0, smul_zero]
    exact sub_eq_zero.1 (hdiff.trans this)
  have hpp := hA hpm hpm' hAeq
  -- so `∑ w v • v = 0`, and affine independence gives `w = 0`
  have hw0 : ∑ v, (w v / c) • (v : E) = 0 := by
    have : p - p' = ∑ v, (w v / c) • (v : E) := by
      simp only [p, p', ← Finset.sum_sub_distrib, ← sub_smul, ← sub_div, ← hwpn]
    rw [← this]
    change ∑ v, (wp v / c) • (v : E) - ∑ v, (wn v / c) • (v : E) = 0
    rw [hpp, sub_self]
  have hwc : ∑ v, w v / c = 0 := by rw [← Finset.sum_div, hw, zero_div]
  have := hs (fun v => w v / c) hwc (by
    rw [Finset.weightedVSub_eq_linear_combination _ hwc]
    simpa using hw0)
  intro v
  have hv := this v
  simpa [hc] using hv

/-! ### Refining so that a PL map is affine on every piece -/

/-- **Refinement.** A finite union of simplices in `|K|` is a finite union of simplices on each
of which a map PL on `|K|` is affine. -/
theorem exists_refine_affine {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f)
    (T : Finset (Finset (Fin (N + 1) → ℝ)))
    (hT : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → Fin (N + 1) → ℝ))
    (hTK : ∀ s ∈ T, convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ K.space) :
    ∃ T' : Finset (Finset (Fin (N + 1) → ℝ)),
      (∀ u ∈ T', AffineIndependent ℝ ((↑) : u → Fin (N + 1) → ℝ)) ∧
      (⋃ u ∈ T', convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) =
        ⋃ s ∈ T, convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
      ∀ u ∈ T', ∃ A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
        EqOn f A (convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) := by
  classical
  have hfPL := hf.isPiecewiseAffineOn
  have htri : ∀ s : T, ∃ L : Geometry.SimplicialComplex ℝ (Fin (N + 1) → ℝ),
      L.faces.Finite ∧ L.space = convexHull ℝ (s.1 : Set (Fin (N + 1) → ℝ)) ∧
      ∀ u ∈ L.faces, ∀ c : Fin d, ∃ A : (Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ,
        EqOn (fun x => f x c) A (convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) := fun s => by
    have hcoord : ∀ c : Fin d, TauCeti.IsPiecewiseAffineOn (fun x => f x c)
        (convexHull ℝ (s.1 : Set (Fin (N + 1) → ℝ))) := fun c =>
      ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj c : (Fin d → ℝ) →L[ℝ] ℝ).toContinuousAffineMap univ).comp
        (hfPL.mono (hTK s.1 s.2)) (mapsTo_univ _ _))
    exact RegNbhd.exists_triangulation (Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.1.finite_toSet)
      (hT s.1 s.2).isConvexPolyhedron_convexHull (fun c : Fin d => fun x => f x c) hcoord
  choose L hLf hLs hLa using htri
  refine ⟨Finset.univ.biUnion fun s : T => (hLf s).toFinset, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨s, -, hus⟩ := Finset.mem_biUnion.1 hu
    exact (L s).indep ((hLf s).mem_toFinset.1 hus)
  · ext x
    simp only [mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      exists_prop]
    constructor
    · rintro ⟨u, ⟨s, hus⟩, hxu⟩
      have hx : x ∈ (L s).space := by
        rw [Geometry.SimplicialComplex.space, mem_iUnion₂]
        exact ⟨u, hus, hxu⟩
      rw [hLs s] at hx
      exact ⟨s, s.2, hx⟩
    · rintro ⟨s, hs, hxs⟩
      have hx : x ∈ (L ⟨s, hs⟩).space := by rw [hLs]; exact hxs
      rw [Geometry.SimplicialComplex.space, mem_iUnion₂] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      exact ⟨u, ⟨⟨s, hs⟩, hu⟩, hxu⟩
  · obtain ⟨s, -, hus⟩ := Finset.mem_biUnion.1 hu
    choose A hA using hLa s u ((hLf s).mem_toFinset.1 hus)
    refine ⟨AffineMap.pi fun c => (A c).toAffineMap, fun x hx => ?_⟩
    funext c
    simp only [AffineMap.pi_apply]
    exact hA c hx

end TopComb.MW

module

public import TopComb.Unknot.ExpansionInv
public import TopComb.PLMfd.RelApprox

@[expose] public section

/-!
# Neighborhood functions for compatible relative cuts

The two embedded sheets must inherit the same cut in their parameter space, and the two cuts
must agree along the boundary of the ambient ball. Extending prescribed PL heights from compact
subpolyhedra gives both equalities pointwise, before choosing a level set.
-/

noncomputable section

open Set Geometry TauCeti

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend a real PL function from a compact subpolyhedron by simplexwise affine interpolation.
Only the existing affine pieces of the prescribed function have to be marked. -/
theorem exists_pl_extension {P Q : Set E} (hP : IsCompactPolyhedron P) (hQ : IsCompactPolyhedron Q)
    (hQP : Q ⊆ P) {f : E → ℝ} (hf : TauCeti.IsPLOn f Q) : ∃ g : E → ℝ, TauCeti.IsPLOn g P ∧ EqOn g f Q := by
  classical
  obtain ⟨N, C, A, hC, cov, hA⟩ := isPiecewiseAffineOn_iff.1
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hQ.isCompact)
  obtain ⟨K, ⟨hK, hKP⟩, marked, _⟩ := hP.exists_triangulation
    (Y := fun i => Q ∩ C i) (fun i => hQ.inter_convexPolyhedron (hC i))
    (fun _ => inter_subset_left.trans hQP) (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  have : Finite K.faces := hK.to_subtype
  obtain ⟨g, _, _, affine⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _) f
  choose D vertices hull using affine
  refine ⟨g, IsPiecewiseAffineOn.isPLOn (isPiecewiseAffineOn_of_finite (ι := K.faces)
    (C := fun s => convexHull ℝ ((s : Finset E) : Set E)) (A := fun s => D s.1 s.2)
    (fun s => AffineIndependent.isConvexPolyhedron_convexHull (K.indep s.2)) ?_ ?_), ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hKP ▸ hx)
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · intro s x hx
    exact hull s.1 s.2 hx.2
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (cov hx)
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 ((marked i).2.ge ⟨hx, hi⟩)
    have markedFace := mem_subcomplexIn_faces.1 hs
    have hv : EqOn (D s markedFace.1) (A i) (s : Set E) := fun v hv =>
      (vertices s markedFace.1 hv).trans (hA i (markedFace.2 (subset_convexHull ℝ _ hv)))
    exact (hull s markedFace.1 hxs).trans ((AffineMap.eqOn_affineSpan (f := (D s markedFace.1).toAffineMap)
      (g := (A i).toAffineMap) hv (convexHull_subset_affineSpan _ hxs)).trans (hA i ⟨hx, hi⟩).symm)

/-- Extend a nonnegative prescribed height on `Q` with the exact zero set `H` in the ambient
polyhedron. The height on `Q` is kept pointwise even where `Q` meets the zero set. -/
theorem exists_relative_nbhdFn {P H Q : Set E} (hP : IsCompactPolyhedron P) (hH : IsCompactPolyhedron H)
    (hQ : IsCompactPolyhedron Q) (hHP : H ⊆ P) (hQP : Q ⊆ P) {f : E → ℝ}
    (hf : TauCeti.IsPLOn f Q) (hn : ∀ x ∈ Q, 0 ≤ f x) (hz : ∀ x ∈ Q, f x = 0 ↔ x ∈ H) :
    ∃ ψ : E → ℝ, IsNbhdFn P H ψ ∧ EqOn ψ f Q := by
  classical
  let R := Q ∪ H
  let f₀ := Q.piecewise f (fun _ => 0)
  have fQ : EqOn f₀ f Q := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have fH (x) (h : x ∈ H) : f₀ x = 0 := by
    by_cases hq : x ∈ Q
    · exact (fQ hq).trans ((hz x hq).2 h)
    · exact piecewise_eq_of_notMem _ _ _ hq
  have hR := hQ.union hH
  have hRP : R ⊆ P := union_subset hQP hHP
  obtain ⟨g, hg, gR⟩ := exists_pl_extension (f := f₀) hP hR hRP (isPLOn_union hQ hH (hf.congr fQ)
    ((isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0:ℝ)) H).congr fH))
  obtain ⟨χ, hχ, χn, χz⟩ := exists_isNbhdFn hP hR hRP
  let ψ (x : E) := max 0 (g x) + χ x
  have eqQ (x) (hx : x ∈ Q) : ψ x = f x := by
    have h := gR (Or.inl hx)
    change max 0 (g x) + χ x = _
    rw [h, fQ hx, max_eq_right (hn x hx), (χz x (hQP hx)).2 (Or.inl hx), add_zero]
  have eqH (x) (hx : x ∈ H) : ψ x = 0 := by
    change max 0 (g x) + χ x = _
    rw [gR (Or.inr hx), fH x hx, max_self, (χz x (hHP hx)).2 (Or.inr hx), add_zero]
  refine ⟨ψ, ⟨isPLOn_add (isPLOn_max (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0:ℝ)) P) hg) hχ,
    fun x hx => add_nonneg (le_max_left _ _) (χn x hx), fun x hx => ⟨fun h => ?_, eqH x⟩⟩, fun _ hx => eqQ _ hx⟩
  have zer := (add_eq_zero_iff_of_nonneg (le_max_left _ _) (χn x hx)).1 h
  rcases (χz x hx).1 zer.2 with hq | hh
  · exact (hz x hq).1 ((eqQ x hq).symm.trans h)
  · exact hh

/-- Prescribe the neighborhood function on two pieces which meet compatibly. -/
theorem exists_relative_nbhdFn_two {P H Q R : Set E} (hP : IsCompactPolyhedron P) (hH : IsCompactPolyhedron H)
    (hQ : IsCompactPolyhedron Q) (hR : IsCompactPolyhedron R) (hHP : H ⊆ P) (hQP : Q ⊆ P) (hRP : R ⊆ P)
    {f g : E → ℝ} (hf : IsNbhdFn Q H f) (hg : IsNbhdFn R H g) (agree : EqOn f g (Q ∩ R)) :
    ∃ ψ : E → ℝ, IsNbhdFn P H ψ ∧ EqOn ψ f Q ∧ EqOn ψ g R := by
  classical
  let s := Q.piecewise f g
  have eqQ : EqOn s f Q := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have eqR : EqOn s g R := by
    intro x hx
    by_cases h : x ∈ Q
    · exact (eqQ h).trans (agree ⟨h, hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  obtain ⟨ψ, hn, eq⟩ := exists_relative_nbhdFn (f := s) hP hH (hQ.union hR) hHP (union_subset hQP hRP)
    (isPLOn_union hQ hR (hf.1.congr eqQ) (hg.1.congr eqR)) (by
      rintro x (hx | hx)
      · rw [eqQ hx]; exact hf.2.1 x hx
      · rw [eqR hx]; exact hg.2.1 x hx) (by
      rintro x (hx | hx)
      · rw [eqQ hx]; exact hf.2.2 x hx
      · rw [eqR hx]; exact hg.2.2 x hx)
  exact ⟨ψ, hn, fun _ hx => (eq (Or.inl hx)).trans (eqQ hx), fun _ hx => (eq (Or.inr hx)).trans (eqR hx)⟩

/-- Two ambient neighborhood functions with common values on a fixed subpolyhedron `D` and
prescribed, possibly different values on `X` and `Y`. This does not require the two sheets to
be disjoint. -/
theorem exists_simultaneous_nbhdFns {P H D X Y : Set E} (hP : IsCompactPolyhedron P)
    (hH : IsCompactPolyhedron H) (hD : IsCompactPolyhedron D) (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) (hHP : H ⊆ P) (hDP : D ⊆ P) (hXP : X ⊆ P) (hYP : Y ⊆ P)
    {f g : E → ℝ} (hf : IsNbhdFn X H f) (hg : IsNbhdFn Y H g)
    (tr : X ∩ D = Y ∩ D) (agree : EqOn f g (X ∩ D)) :
    ∃ ψ χ : E → ℝ, IsNbhdFn P H ψ ∧ IsNbhdFn P H χ ∧ EqOn ψ χ D ∧ EqOn ψ f X ∧ EqOn χ g Y := by
  obtain ⟨β, hb, bf⟩ := exists_relative_nbhdFn hD (hH.inter hD) (hX.inter hD)
    inter_subset_right inter_subset_right (hf.1.mono inter_subset_left) (fun x hx => hf.2.1 x hx.1)
    (fun x hx => (hf.2.2 x hx.1).trans (and_iff_left hx.2).symm)
  have hβ : IsNbhdFn D H β := ⟨hb.1, hb.2.1, fun x hx => (hb.2.2 x hx).trans (and_iff_left hx)⟩
  obtain ⟨ψ, hψ, ψf, ψb⟩ := exists_relative_nbhdFn_two hP hH hX hD hHP hXP hDP hf hβ bf.symm
  obtain ⟨χ, hχ, χg, χb⟩ := exists_relative_nbhdFn_two hP hH hY hD hHP hYP hDP hg hβ
    (fun _ hy => (agree (tr.ge hy)).symm.trans (bf (tr.ge hy)).symm)
  exact ⟨ψ, χ, hψ, hχ, ψb.trans χb.symm, ψf, χg⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pull a prescribed cut height `ρ` through two parametrizations. When the common meridian is
the entire trace of the zero set `H` on each sheet, the ambient cuts agree at every source
point and at every fixed boundary point, for every real threshold. -/
theorem exists_parametrized_cutFunctions {P H D X Y : Set E} {S : Set F}
    (hP : IsCompactPolyhedron P) (hH : IsCompactPolyhedron H) (hD : IsCompactPolyhedron D)
    (hS : IsCompactPolyhedron S) (hHP : H ⊆ P) (hDP : D ⊆ P) (hX : X ⊆ P) (hY : Y ⊆ P)
    (i : PLEquiv S X) (j : PLEquiv S Y) {ρ : F → ℝ} (hρ : TauCeti.IsPLOn ρ S) (hn : ∀ x ∈ S, 0 ≤ ρ x)
    (zi : ∀ z : S, ρ z = 0 ↔ (i.toHomeomorph z : E) ∈ H)
    (zj : ∀ z : S, ρ z = 0 ↔ (j.toHomeomorph z : E) ∈ H)
    (rim : ∀ z : S, (i.toHomeomorph z : E) ∈ D ↔ (j.toHomeomorph z : E) ∈ D)
    (agree : ∀ z : S, (i.toHomeomorph z : E) ∈ D → (i.toHomeomorph z : E) = j.toHomeomorph z) :
    ∃ ψ χ : E → ℝ, IsNbhdFn P H ψ ∧ IsNbhdFn P H χ ∧ EqOn ψ χ D ∧
      (∀ z : S, ψ (i.toHomeomorph z) = ρ z) ∧ ∀ z : S, χ (j.toHomeomorph z) = ρ z := by
  have transfer {Z : Set E} (m : PLEquiv S Z) (zm : ∀ z : S, ρ z = 0 ↔ (m.toHomeomorph z : E) ∈ H) :
      ∃ f : E → ℝ, IsNbhdFn Z H f ∧ ∀ z : S, f (m.toHomeomorph z) = ρ z := by
    obtain ⟨_, s, _, hs, _, he⟩ := m.exists_maps
    have ev (z : S) : s (m.toHomeomorph z) = z.val :=
      (he (m.toHomeomorph z)).trans (congrArg Subtype.val (m.toHomeomorph.symm_apply_apply z))
    have smap : MapsTo s Z S := fun y hy => by
      change s (⟨y, hy⟩ : Z) ∈ S
      rw [he]
      exact (m.toHomeomorph.symm ⟨y, hy⟩).2
    refine ⟨ρ ∘ s, ⟨hρ.comp hs smap, ?_, ?_⟩,
      fun z => congrArg ρ (ev z)⟩
    · intro y hy
      obtain ⟨z, eq⟩ := m.toHomeomorph.surjective ⟨y, hy⟩
      have ey : (m.toHomeomorph z : E) = y := congrArg Subtype.val eq
      rw [← ey, Function.comp_apply, ev]
      exact hn z z.2
    · intro y hy
      obtain ⟨z, eq⟩ := m.toHomeomorph.surjective ⟨y, hy⟩
      have ey : (m.toHomeomorph z : E) = y := congrArg Subtype.val eq
      rw [← ey, Function.comp_apply, ev]
      exact zm z
  obtain ⟨f, hf, feq⟩ := transfer i zi
  obtain ⟨g, hg, geq⟩ := transfer j zj
  have trace : X ∩ D = Y ∩ D := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      obtain ⟨z, eq⟩ := i.toHomeomorph.surjective ⟨x, hx⟩
      have ex : (i.toHomeomorph z : E) = x := congrArg Subtype.val eq
      exact ⟨((agree z (ex ▸ hd)).symm.trans ex) ▸ (j.toHomeomorph z).2, hd⟩
    · rintro ⟨hy, hd⟩
      obtain ⟨z, eq⟩ := j.toHomeomorph.surjective ⟨x, hy⟩
      have ex : (j.toHomeomorph z : E) = x := congrArg Subtype.val eq
      exact ⟨((agree z ((rim z).2 (ex ▸ hd))).trans ex) ▸ (i.toHomeomorph z).2, hd⟩
  obtain ⟨ψ, χ, hψ, hχ, fixed, ψf, χg⟩ := exists_simultaneous_nbhdFns hP hH hD (i.isCompactPolyhedron hS)
    (j.isCompactPolyhedron hS) hHP hDP hX hY hf hg trace (by
      rintro x ⟨hx, hd⟩
      obtain ⟨z, eq⟩ := i.toHomeomorph.surjective ⟨x, hx⟩
      have ex : (i.toHomeomorph z : E) = x := congrArg Subtype.val eq
      exact (congrArg f ex).symm.trans ((feq z).trans ((geq z).symm.trans
        (congrArg g ((agree z (ex ▸ hd)).symm.trans ex)))))
  exact ⟨ψ, χ, hψ, hχ, fixed, fun z => (ψf (i.toHomeomorph z).2).trans (feq z),
    fun z => (χg (j.toHomeomorph z).2).trans (geq z)⟩

end TopComb.MW.LML

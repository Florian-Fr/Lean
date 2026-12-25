module

public import TopComb.PLMfd.PLEquiv
public import TopComb.Unknot.ExpansionTools
public import TopComb.MW.LinearFrame.Cap.PLTools
public import TauCeti.Topology.PL.Lipschitz
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

@[expose] public section

/-!
# Limits of piecewise-linear maps in the Lipschitz norm

J. H. C. Whitehead's triangulation of a smooth manifold (*On C¹-complexes*, Ann. of Math. 41
(1940)) approximates maps that are smooth on every simplex of a complex by piecewise-linear maps,
together with their first derivatives. On a compact polyhedron `P` in a finite-dimensional space
we use the closure of the piecewise-linear maps in the Lipschitz norm in place of the maps that are
smooth on the simplices of a triangulation. No triangulation of `P` has to be carried along.

* `SmallOn P ε u`: the map `u` is bounded by `ε` and `ε`-Lipschitz on `P`.
* `IsPLLimitOn P u`: for every `ε > 0` some PL map on `P` differs from `u` by an `ε`-small map.
* `exists_isPLOn_extension`: a PL map on a compact subpolyhedron extends to a compact polyhedron.
* `IsPLOn.exists_smallOn`: PL maps on compact polyhedra are bounded and Lipschitz.
* `IsPLLimitOn.of_forall_near`, `.add`, `.clm_comp`, `.comp_isPLOn`: closure properties.
* `IsPLLimitOn.extend_zero`: extension by zero over a second polyhedron, if the map vanishes near
  the intersection.
-/

open Set Metric Geometry TauCeti Module

namespace TopComb.EquivariantTriangulation

/-! ### Small maps -/

section Small

variable {V V' F F' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V']
  [NormedAddCommGroup F] [NormedAddCommGroup F']

/-- The map `u` is bounded by `ε` and Lipschitz with constant `ε` on `P`. -/
def SmallOn (P : Set V) (ε : ℝ) (u : V → F) : Prop :=
  ∀ x ∈ P, ‖u x‖ ≤ ε ∧ ∀ y ∈ P, ‖u x - u y‖ ≤ ε * ‖x - y‖

namespace SmallOn

variable {P Q : Set V} {ε ε' : ℝ} {u v : V → F}

theorem congr (h : SmallOn P ε u) (he : EqOn v u P) : SmallOn P ε v := fun x hx => by
  rw [he hx]
  exact ⟨(h x hx).1, fun y hy => by rw [he hy]; exact (h x hx).2 y hy⟩

theorem mono_set (h : SmallOn P ε u) (hQ : Q ⊆ P) : SmallOn Q ε u := fun x hx =>
  ⟨(h x (hQ hx)).1, fun y hy => (h x (hQ hx)).2 y (hQ hy)⟩

theorem mono (h : SmallOn P ε u) (he : ε ≤ ε') : SmallOn P ε' u := fun x hx =>
  ⟨(h x hx).1.trans he, fun y hy => ((h x hx).2 y hy).trans (by gcongr)⟩

theorem add (hu : SmallOn P ε u) (hv : SmallOn P ε' v) :
    SmallOn P (ε + ε') fun x => u x + v x := fun x hx =>
  ⟨(norm_add_le _ _).trans (add_le_add (hu x hx).1 (hv x hx).1), fun y hy => by
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hu x hx).2 y hy) ((hv x hx).2 y hy))⟩

theorem neg (hu : SmallOn P ε u) : SmallOn P ε fun x => -u x := fun x hx =>
  ⟨by rw [norm_neg]; exact (hu x hx).1, fun y hy => by
    rw [neg_sub_neg, norm_sub_rev]; exact (hu x hx).2 y hy⟩

theorem prodMk {w : V → F'} (hu : SmallOn P ε u) (hw : SmallOn P ε w) :
    SmallOn P ε fun x => (u x, w x) := fun x hx =>
  ⟨max_le (hu x hx).1 (hw x hx).1, fun y hy =>
    max_le ((hu x hx).2 y hy) ((hw x hx).2 y hy)⟩

theorem const (c : F) (hc : ‖c‖ ≤ ε) : SmallOn P ε fun _ => c := fun _ _ =>
  ⟨hc, fun _ _ => by
    simp only [sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg c).trans hc) (norm_nonneg _)⟩

theorem sum {ι : Type*} (s : Finset ι) {e : ι → ℝ} {w : ι → V → F}
    (h : ∀ i ∈ s, SmallOn P (e i) (w i)) :
    SmallOn P (∑ i ∈ s, e i) fun x => ∑ i ∈ s, w i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) (0 : F) (by simp)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem comp {j : V' → V} {A : Set V'} {C : ℝ} (hu : SmallOn P ε u) (hε : 0 ≤ ε)
    (hj : MapsTo j A P) (hC : ∀ x ∈ A, ∀ y ∈ A, ‖j x - j y‖ ≤ C * ‖x - y‖) (h1 : 1 ≤ C) :
    SmallOn A (C * ε) (u ∘ j) := fun x hx =>
  ⟨(hu _ (hj hx)).1.trans (le_mul_of_one_le_left hε h1), fun y hy =>
    ((hu _ (hj hx)).2 _ (hj hy)).trans (by
      rw [mul_comm C ε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC x hx y hy) hε)⟩

theorem continuousOn (hu : SmallOn P ε u) (hε : 0 ≤ ε) : ContinuousOn u P := by
  refine LipschitzOnWith.continuousOn (K := ⟨ε, hε⟩) (LipschitzOnWith.of_dist_le_mul ?_)
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact (hu x hx).2 y hy

section NormedSpace

variable [NormedSpace ℝ F] [NormedSpace ℝ F']

theorem clm_comp (hu : SmallOn P ε u) (L : F →L[ℝ] F') :
    SmallOn P (‖L‖ * ε) fun x => L (u x) := fun x hx =>
  ⟨(L.le_opNorm _).trans (by gcongr; exact (hu x hx).1), fun y hy => by
    rw [← map_sub, mul_assoc]
    exact (L.le_opNorm _).trans (by gcongr; exact (hu x hx).2 y hy)⟩

/-- A bounded Lipschitz function times a map that is small where the function does not
vanish. -/
theorem smul_of_ne_zero {l : V → ℝ} {b : V → F} {C : ℝ} (hl : SmallOn P C l) (hε : 0 ≤ ε)
    (hb : ∀ x ∈ P, l x ≠ 0 → ‖b x‖ ≤ ε ∧ ∀ y ∈ P, l y ≠ 0 → ‖b x - b y‖ ≤ ε * ‖x - y‖) :
    SmallOn P (2 * C * ε) fun x => l x • b x := by
  intro x hx
  have hC : 0 ≤ C := (norm_nonneg _).trans (hl x hx).1
  constructor
  · by_cases h : l x = 0
    · simp only [h, zero_smul, norm_zero]; positivity
    · rw [norm_smul]
      calc ‖l x‖ * ‖b x‖ ≤ C * ε := by gcongr; exacts [(hl x hx).1, (hb x hx h).1]
        _ ≤ 2 * C * ε := by nlinarith [mul_nonneg hC hε]
  · intro y hy
    -- one of the two values of `l` may be zero
    have key : ∀ x ∈ P, ∀ y ∈ P, l y = 0 → ‖l x • b x - l y • b y‖ ≤ C * ε * ‖x - y‖ := by
      intro x hx y hy h0
      rw [h0, zero_smul, sub_zero]
      by_cases h : l x = 0
      · simp only [h, zero_smul, norm_zero]; positivity
      · have := (hl x hx).2 y hy
        rw [h0, sub_zero] at this
        rw [norm_smul]
        calc ‖l x‖ * ‖b x‖ ≤ (C * ‖x - y‖) * ε := by gcongr; exact (hb x hx h).1
          _ = C * ε * ‖x - y‖ := by ring
    have hle : C * ε * ‖x - y‖ ≤ 2 * C * ε * ‖x - y‖ := by
      have : 0 ≤ C * ε * ‖x - y‖ := by positivity
      linarith
    by_cases hy0 : l y = 0
    · exact (key x hx y hy hy0).trans hle
    by_cases hx0 : l x = 0
    · rw [norm_sub_rev, norm_sub_rev x y] at *
      exact (key y hy x hx hx0).trans hle
    · have h1 : l x • b x - l y • b y = l x • (b x - b y) + (l x - l y) • b y := by
        rw [smul_sub, sub_smul]; abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      calc ‖l x‖ * ‖b x - b y‖ + ‖l x - l y‖ * ‖b y‖
          ≤ C * (ε * ‖x - y‖) + (C * ‖x - y‖) * ε := by
            gcongr
            exacts [(hl x hx).1, (hb x hx hx0).2 y hy hy0, (hl x hx).2 y hy, (hb y hy hy0).1]
        _ = 2 * C * ε * ‖x - y‖ := by ring

end NormedSpace

end SmallOn

end Small

variable {V V' F F' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ### Piecewise-linear maps on compact polyhedra -/

section PL

variable [FiniteDimensional ℝ V]

/-- **Extension of PL maps**: a PL map on a compact subpolyhedron extends to a PL map on the
polyhedron, by interpolation on a triangulation that has the pieces of the map as
subcomplexes. -/
theorem exists_isPLOn_extension {P Q : Set V} (hP : IsCompactPolyhedron P)
    (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P) {f : V → F} (hf : TauCeti.IsPLOn f Q) :
    ∃ g : V → F, TauCeti.IsPLOn g P ∧ EqOn g f Q := by
  classical
  obtain ⟨N, C, A, hC, cov, hA⟩ := isPiecewiseAffineOn_iff.1
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hQ.isCompact)
  obtain ⟨K, ⟨hK, hKP⟩, marked, -⟩ := hP.exists_triangulation
    (Y := fun i => Q ∩ C i) (fun i => hQ.inter_convexPolyhedron (hC i))
    (fun _ => inter_subset_left.trans hQP) (M := Empty) (F := ℝ) (f := Empty.elim)
    (fun m => m.elim)
  have : Finite K.faces := hK.to_subtype
  obtain ⟨g, -, -, affine⟩ :=
    SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _) f
  choose D vertices hull using affine
  refine ⟨g, IsPiecewiseAffineOn.isPLOn (isPiecewiseAffineOn_of_finite (ι := K.faces)
    (C := fun s => convexHull ℝ ((s : Finset V) : Set V)) (A := fun s => D s.1 s.2)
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
    have hv : EqOn (D s markedFace.1) (A i) (s : Set V) := fun v hv =>
      (vertices s markedFace.1 hv).trans
        (hA i (markedFace.2 (subset_convexHull ℝ _ hv)))
    exact (hull s markedFace.1 hxs).trans
      ((AffineMap.eqOn_affineSpan (f := (D s markedFace.1).toAffineMap)
        (g := (A i).toAffineMap) hv (convexHull_subset_affineSpan _ hxs)).trans
        (hA i ⟨hx, hi⟩).symm)

omit [FiniteDimensional ℝ V] in
/-- A compact polyhedron lies in the convex hull of a finite set. -/
theorem exists_finset_subset_convexHull {P : Set V} (hP : IsCompactPolyhedron P) :
    ∃ u : Finset V, P ⊆ convexHull ℝ (u : Set V) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hP
  refine ⟨hK.toFinset.biUnion id, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact convexHull_mono (Finset.coe_subset.2
    (Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs))) hxs

/-- **PL maps on compact polyhedra are bounded and Lipschitz.** -/
theorem _root_.TauCeti.IsPLOn.exists_smallOn {P : Set V} (hP : IsCompactPolyhedron P) {f : V → F}
    (hf : TauCeti.IsPLOn f P) : ∃ C : ℝ, 1 ≤ C ∧ SmallOn P C f := by
  obtain ⟨u, hPQ⟩ := exists_finset_subset_convexHull hP
  have hQ := isCompactPolyhedron_convexHull_finset u
  obtain ⟨g, hg, hgf⟩ := exists_isPLOn_extension hQ hP hPQ hf
  obtain ⟨K, hK⟩ := (hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    hQ.isCompact).exists_lipschitzOnWith (convex_convexHull ℝ _)
  obtain ⟨M, hM⟩ := hP.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 (max K M), le_max_left _ _, fun x hx =>
    ⟨(hM x hx).trans ((le_max_right _ _).trans (le_max_right _ _)), fun y hy => ?_⟩⟩
  rw [← hgf hx, ← hgf hy]
  have := hK.dist_le_mul x (hPQ hx) y (hPQ hy)
  rw [dist_eq_norm, dist_eq_norm] at this
  exact this.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))

end PL

/-! ### Limits of piecewise-linear maps -/

/-- The map `u` is a **limit of PL maps in the Lipschitz norm** on `P`: for every `ε > 0` some PL
map on `P` differs from `u` by a map that is bounded by `ε` and `ε`-Lipschitz. -/
def IsPLLimitOn (P : Set V) (u : V → F) : Prop :=
  ∀ ε > 0, ∃ s : V → F, TauCeti.IsPLOn s P ∧ SmallOn P ε fun x => s x - u x

namespace IsPLLimitOn

open MW.LinearFrame.Cap

variable {P Q : Set V} {u v : V → F}

theorem of_isPLOn (h : TauCeti.IsPLOn u P) : IsPLLimitOn P u := fun ε hε =>
  ⟨u, h, (SmallOn.const (0 : F) (by simpa using hε.le)).congr fun x _ => sub_self _⟩

theorem congr (h : IsPLLimitOn P u) (he : EqOn v u P) : IsPLLimitOn P v := fun ε hε => by
  obtain ⟨s, hs, hsu⟩ := h ε hε
  exact ⟨s, hs, hsu.congr fun x hx => by simp only [he hx]⟩

theorem mono (h : IsPLLimitOn P u) (hQ : Q ⊆ P) : IsPLLimitOn Q u := fun ε hε => by
  obtain ⟨s, hs, hsu⟩ := h ε hε
  exact ⟨s, hs.mono hQ, hsu.mono_set hQ⟩

/-- Limits of limits of PL maps are limits of PL maps. -/
theorem of_forall_near
    (h : ∀ ε > 0, ∃ v : V → F, IsPLLimitOn P v ∧ SmallOn P ε fun x => v x - u x) :
    IsPLLimitOn P u := fun ε hε => by
  obtain ⟨v, hv, hvu⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hsv⟩ := hv (ε / 2) (half_pos hε)
  exact ⟨s, hs, ((hsv.add hvu).mono (add_halves ε).le).congr fun x _ => by simp⟩

theorem add (hu : IsPLLimitOn P u) (hv : IsPLLimitOn P v) :
    IsPLLimitOn P fun x => u x + v x := fun ε hε => by
  obtain ⟨s, hs, hsu⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨t, ht, htv⟩ := hv (ε / 2) (half_pos hε)
  exact ⟨fun x => s x + t x, MW.LinearFrame.Cap.isPLOn_add hs ht,
    ((hsu.add htv).mono (add_halves ε).le).congr fun x _ => add_sub_add_comm _ _ _ _⟩

theorem clm_comp (hu : IsPLLimitOn P u) (L : F →L[ℝ] F') : IsPLLimitOn P fun x => L (u x) := by
  intro ε hε
  obtain ⟨s, hs, hsu⟩ := hu (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨fun x => L (s x), (isPLOn_clm L univ).comp hs fun _ _ => mem_univ _,
    ((hsu.clm_comp L).mono ?_).congr fun x _ => by simp⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg L]

theorem neg (hu : IsPLLimitOn P u) : IsPLLimitOn P fun x => -u x :=
  hu.clm_comp (-ContinuousLinearMap.id ℝ F)

theorem sub (hu : IsPLLimitOn P u) (hv : IsPLLimitOn P v) : IsPLLimitOn P fun x => u x - v x :=
  (hu.add hv.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem const (c : F) : IsPLLimitOn P fun _ => c := of_isPLOn (isPLOn_const c P)

theorem sum {ι : Type*} (s : Finset ι) {w : ι → V → F} (h : ∀ i ∈ s, IsPLLimitOn P (w i)) :
    IsPLLimitOn P fun x => ∑ i ∈ s, w i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem smul_const {l : V → ℝ} (hl : IsPLLimitOn P l) (c : F) : IsPLLimitOn P fun x => l x • c :=
  hl.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight c)

theorem prodMk {w : V → F'} (hu : IsPLLimitOn P u) (hw : IsPLLimitOn P w) :
    IsPLLimitOn P fun x => (u x, w x) :=
  ((hu.clm_comp (ContinuousLinearMap.inl ℝ F F')).add
    (hw.clm_comp (ContinuousLinearMap.inr ℝ F F'))).congr fun x _ => by simp

/-- A map to a finite-dimensional space is a limit of PL maps if its composition with every linear
functional is. -/
theorem of_forall_dual [FiniteDimensional ℝ F]
    (h : ∀ φ : F →L[ℝ] ℝ, IsPLLimitOn P fun x => φ (u x)) : IsPLLimitOn P u := by
  let b := Module.finBasis ℝ F
  refine (sum Finset.univ fun i _ => (h (LinearMap.toContinuousLinearMap (b.coord i))).smul_const
    (b i)).congr fun x _ => ?_
  simp

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- Limits of PL maps on a compact polyhedron are bounded and Lipschitz. -/
theorem exists_smallOn (hP : IsCompactPolyhedron P) (hu : IsPLLimitOn P u) :
    ∃ C : ℝ, 1 ≤ C ∧ SmallOn P C u := by
  obtain ⟨s, hs, hsu⟩ := hu 1 one_pos
  obtain ⟨C, hC, hsC⟩ := hs.exists_smallOn hP
  exact ⟨C + 1, by linarith, (hsC.add hsu.neg).congr fun x _ => by simp⟩

theorem continuousOn (hP : IsCompactPolyhedron P) (hu : IsPLLimitOn P u) : ContinuousOn u P := by
  obtain ⟨C, hC, h⟩ := hu.exists_smallOn hP
  exact h.continuousOn (zero_le_one.trans hC)

omit [FiniteDimensional ℝ V] in
/-- Precomposition with a PL map. -/
theorem comp_isPLOn [FiniteDimensional ℝ V'] {A : Set V'} (hA : IsCompactPolyhedron A) {j : V' → V}
    (hu : IsPLLimitOn P u) (hj : TauCeti.IsPLOn j A) (hm : MapsTo j A P) :
    IsPLLimitOn A (u ∘ j) := by
  obtain ⟨C, hC, hjC⟩ := hj.exists_smallOn hA
  intro ε hε
  have h0 : 0 < C := by linarith
  obtain ⟨s, hs, hsu⟩ := hu (ε / C) (by positivity)
  refine ⟨s ∘ j, hs.comp hj hm, ?_⟩
  have := hsu.comp (by positivity) hm (fun x hx => (hjC x hx).2) hC
  rwa [mul_div_cancel₀ _ h0.ne'] at this

/-! ### Extension by zero -/

/-- Cutting a real number off at height `t`. -/
def cut (t y : ℝ) : ℝ := max (-t) (min t y)

theorem cut_of_abs_le {t y : ℝ} (h : |y| ≤ t) : cut t y = y := by
  rw [cut, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem cut_zero (y : ℝ) : cut 0 y = 0 := by
  rw [cut, neg_zero]
  exact max_eq_left (min_le_left _ _)

theorem abs_cut_le {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : |cut t y| ≤ t :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_cut_sub_cut_le (t t' y y' : ℝ) : |cut t y - cut t' y'| ≤ max |t - t'| |y - y'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (abs_min_sub_min_le_max _ _ _ _))
  rw [neg_sub_neg, abs_sub_comm]
  exact le_max_left _ _

omit [FiniteDimensional ℝ V] in
theorem _root_.TauCeti.IsPLOn.cut {t y : V → ℝ} (ht : TauCeti.IsPLOn t P)
    (hy : TauCeti.IsPLOn y P) : TauCeti.IsPLOn (fun x => cut (t x) (y x)) P :=
  MW.LinearFrame.Cap.isPLOn_max (MW.LinearFrame.Cap.isPLOn_neg ht)
    (MW.LinearFrame.Cap.isPLOn_min ht hy)

/-- **Extension by zero.** Let `A` and `B` be compact polyhedra, `F` a limit of PL maps on `A` and
zero on `B`. If a PL function `σ ≥ 0` vanishes on `B` and `F` vanishes at the points of `A`
with `σ < 1`, then `F` is a limit of PL maps on `A ∪ B`. -/
theorem extend_zero {A B : Set V} (hA : IsCompactPolyhedron A) (hB : IsCompactPolyhedron B)
    {f : V → ℝ} (hf : IsPLLimitOn A f) (hfB : ∀ x ∈ B, f x = 0) {σ : V → ℝ}
    (hσ : TauCeti.IsPLOn σ (A ∪ B)) (h0 : ∀ x ∈ A ∪ B, 0 ≤ σ x) (hσB : ∀ x ∈ B, σ x = 0)
    (hσf : ∀ x ∈ A, σ x < 1 → f x = 0) : IsPLLimitOn (A ∪ B) f := by
  classical
  -- `τ = min (1, 2σ)` equals `1` where `σ ≥ 1/2`
  have hτ : TauCeti.IsPLOn (fun x => min 1 (2 * σ x)) (A ∪ B) :=
    MW.LinearFrame.Cap.isPLOn_min (isPLOn_const 1 _) (by
      simpa [mul_comm] using MW.LinearFrame.Cap.isPLOn_smul_const hσ (2 : ℝ))
  set τ : V → ℝ := fun x => min 1 (2 * σ x) with hτdef
  have hτ0 : ∀ x ∈ A ∪ B, 0 ≤ τ x := fun x hx => le_min zero_le_one (by linarith [h0 x hx])
  have hτ1 : ∀ x, τ x ≤ 1 := fun x => min_le_left _ _
  have hτB : ∀ x ∈ B, τ x = 0 := fun x hx => by simp [hτdef, hσB x hx]
  obtain ⟨C, hC1, hC⟩ := hτ.exists_smallOn (hA.union hB)
  intro ε hε
  obtain ⟨s, hs, hsf⟩ := hf (ε / C) (by positivity)
  set η := ε / C with hη
  have hη0 : 0 < η := by positivity
  have hηC : η * C = ε := div_mul_cancel₀ _ (by linarith)
  have hηε : η ≤ ε := by rw [← hηC]; exact le_mul_of_one_le_right hη0.le hC1
  -- the difference with the approximation is cut off at height `η τ`
  let d : V → ℝ := fun x => if x ∈ B then 0 else cut (η * τ x) (s x - f x)
  have hdA : ∀ x ∈ A, d x = cut (η * τ x) (s x - f x) := by
    intro x hx
    by_cases hxB : x ∈ B
    · simp only [d, ite_eq_left hxB, hτB x hxB, mul_zero, cut_zero]
    · simp only [d, ite_eq_right hxB]
  have hdB : ∀ x ∈ B, d x = 0 := fun x hx => ite_eq_left hx
  refine ⟨fun x => f x + d x, ?_, ?_⟩
  · -- the sum is PL on `A ∩ {1/2 ≤ σ}`, on `A ∩ {σ ≤ 1/2}` and on `B`
    have hσA : TauCeti.IsPLOn σ A := hσ.mono subset_union_left
    obtain ⟨M, -, hM⟩ := hσA.exists_smallOn hA
    have hcov : A ⊆ (A ∩ σ ⁻¹' Icc (1 / 2) (max M (1 / 2))) ∪ (A ∩ σ ⁻¹' Icc 0 (1 / 2)) := by
      intro x hx
      rcases le_total (1 / 2) (σ x) with h | h
      · exact Or.inl ⟨hx, h, ((le_abs_self _).trans (hM x hx).1).trans (le_max_left _ _)⟩
      · exact Or.inr ⟨hx, h0 x (Or.inl hx), h⟩
    have hIcc : ∀ a b : ℝ, IsCompactPolyhedron (Icc a b) := by
      intro a b
      rcases le_or_gt a b with h | h
      · rw [← segment_eq_Icc h, ← convexHull_pair]
        simpa using isCompactPolyhedron_convexHull_finset ({a, b} : Finset ℝ)
      · rw [Icc_eq_empty (not_le.2 h)]; exact isCompactPolyhedron_empty
    have h1 := hA.inter_preimage hσA (hIcc (1 / 2) (max M (1 / 2)))
    have h2 := hA.inter_preimage hσA (hIcc 0 (1 / 2))
    have hpl : TauCeti.IsPLOn (fun x => f x + d x) A := by
      refine (TopComb.isPLOn_union h1 h2 ?_ ?_).mono hcov
      · refine (hs.mono inter_subset_left).congr fun x hx => ?_
        have hτx : τ x = 1 := min_eq_left (by linarith [hx.2.1])
        have := (hsf x hx.1).1
        rw [hdA x hx.1, hτx, mul_one, cut_of_abs_le (by simpa using this)]
        ring
      · have : TauCeti.IsPLOn (fun x => cut (η * τ x) (s x)) (A ∩ σ ⁻¹' Icc 0 (1 / 2)) :=
          TauCeti.IsPLOn.cut (by
            simpa [mul_comm] using MW.LinearFrame.Cap.isPLOn_smul_const
              (hτ.mono (inter_subset_left.trans subset_union_left)) η)
            (hs.mono inter_subset_left)
        refine this.congr fun x hx => ?_
        have hfx : f x = 0 := hσf x hx.1 (by linarith [hx.2.2])
        rw [hdA x hx.1, hfx, zero_add, sub_zero]
    exact TopComb.isPLOn_union hA hB hpl ((isPLOn_const (0 : ℝ) B).congr fun x hx => by
      rw [hfB x hx, hdB x hx, add_zero])
  · -- the cut-off difference is small
    have hd : SmallOn (A ∪ B) ε d := by
      have hdle : ∀ x ∈ A ∪ B, |d x| ≤ η * τ x := by
        rintro x hx
        by_cases hxB : x ∈ B
        · rw [hdB x hxB, abs_zero, hτB x hxB, mul_zero]
        · rw [hdA x (hx.resolve_right hxB)]
          exact abs_cut_le (mul_nonneg hη0.le (hτ0 x hx)) _
      have hAB : ∀ x ∈ A ∪ B, ∀ y ∈ B, |d x - d y| ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        rw [hdB y hy, sub_zero]
        have h3 := (hC x hx).2 y (Or.inr hy)
        rw [hτB y hy, sub_zero, Real.norm_of_nonneg (hτ0 x hx)] at h3
        calc |d x| ≤ η * τ x := hdle x hx
          _ ≤ η * (C * ‖x - y‖) := by gcongr
          _ = ε * ‖x - y‖ := by rw [← mul_assoc, hηC]
      intro x hx
      refine ⟨(hdle x hx).trans ((mul_le_of_le_one_right hη0.le (hτ1 x)).trans hηε),
        fun y hy => ?_⟩
      rcases hy with hyA | hyB
      · rcases hx with hxA | hxB
        · rw [hdA x hxA, hdA y hyA]
          refine (abs_cut_sub_cut_le _ _ _ _).trans (max_le ?_ ?_)
          · rw [← mul_sub, abs_mul, abs_of_pos hη0, ← hηC, mul_assoc]
            exact mul_le_mul_of_nonneg_left ((hC x (Or.inl hxA)).2 y (Or.inl hyA)) hη0.le
          · exact ((hsf x hxA).2 y hyA).trans (by gcongr)
        · rw [norm_sub_rev, norm_sub_rev x y]
          exact hAB y (Or.inl hyA) x hxB
      · exact hAB x hx y hyB
    exact hd.congr fun x _ => by simp

end FiniteDimensional

end IsPLLimitOn

end TopComb.EquivariantTriangulation

module

public import TopComb.AlgebraicHelly.ShatterHellyMain

/-!
# The Koszul fractional Helly argument for open families in a topological space

The coordinate Čech and Koszul arguments of `TopComb.AlgebraicHelly` for open families in `ℝ^d`
hold for every finite family of open subsets `U i` of a topological space whose selected unions and
nonempty intersections have zero singular homology over `K` (a field of characteristic two) in the
degrees `q ≥ d`. All ranks are those of singular homology.

## Main results

* `TopComb.BoundaryMinor.coordinateTotal_open_weight_acyclic_topological`: the Koszul weight bound.
* `TopComb.BoundaryMinor.top_open_faces_bound`: the bound for the number of intersecting
  `(d + 1)`-element subfamilies.
* `TopComb.BoundaryMinor.top_open_fractionalHelly`: the fractional Helly theorem with the constant
  `1 / (B d 2^(d+1) (d+1)!)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Module TopologicalSpace
open TopComb.Leray ShatterKoszul
open TopComb.AlgebraicHelly

namespace TopComb.BoundaryMinor

variable {X : TopCat.{0}} {J : Type} [LinearOrder J] {K : Type} [Field K] [CharP K 2]

/-- The union of the members of a family of open sets. -/
def topCechUnion (A : J → Opens X) : Opens X :=
  ⟨⋃ i, (A i : Set X), isOpen_iUnion fun i => (A i).isOpen⟩

omit [LinearOrder J] in
theorem le_topCechUnion (A : J → Opens X) (i : J) : A i ≤ topCechUnion A :=
  fun _ hx => Set.mem_iUnion.mpr ⟨i,hx⟩

omit [LinearOrder J] in
theorem topRelativeCechOpen_cover (A : J → Opens X) :
    ⋃ i, (relativeCechOpen X A (topCechUnion A) i : Set (topCechUnion A)) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

/-- The singular homology over `K` in degree `q` of the union of the members of a family of
open sets with indices in `T` vanishes. -/
def selectedUnionVanishing (A : J → Opens X) (T : Finset J) (q : ℕ) : Prop :=
   IsZero (((singularHomologyFunctor (ModuleCat.{0} K) q).obj (CechCoeff K)).obj
      (TopCat.of (topCechUnion (maskedCechOpen X A T))))

omit [CharP K 2] in
variable (K) (T : Finset J) in
theorem supportedCechStrand_exact_topological
    (A' : J → Opens X) (q : ℕ) (hZ : selectedUnionVanishing (K := K) A' T (q+1))
    (x : SupportedCechStrand X K A' T (q+1))
    (hx : supportedCechStrandD X K A' T
      (topCechUnion (maskedCechOpen X A' T))
      (le_topCechUnion _) (q+1) x = fun _ _ _ _ => 0) :
    ∃ y : SupportedCechStrand X K A' T q,
      supportedCechStrandD X K A' T
        (topCechUnion (maskedCechOpen X A' T)) (le_topCechUnion _) q y = x := by
  have hx' := congrArg (supportedCechStrandToMasked X K A' T) hx
  rw [supportedCechStrandD, supportedCechStrandToMasked_fromMasked] at hx'
  have h0 : supportedCechStrandToMasked X K A' T
      (fun _ _ _ _ => 0 : SupportedCechStrand X K A' T (q+2)) = fun _ _ _ _ => 0 := by
    funext p r h s
    by_cases hs : s.val ⊆ T <;> simp [supportedCechStrandToMasked,hs]
  rw [h0] at hx'
  obtain ⟨y,hy⟩ := supportedCech_exact X K (maskedCechOpen X A' T) _ (le_topCechUnion _)
      (topRelativeCechOpen_cover _) q hZ _ hx'
  refine ⟨supportedCechStrandFromMasked X K A' T y, ?_⟩
  rw [supportedCechStrandD, supportedCechStrandToMasked_fromMasked,hy,
    supportedCechStrandFromMasked_toMasked]


variable (T : Finset J) in
theorem natCechCube_exact_topological
    (A' : J → Opens X) (q : ℕ) (hZ : selectedUnionVanishing (K := K) A' T (q+1))
    (x : NatCechCubeTotal (singularOpenCochains (F := K) X A') T (q+1))
    (hx : natCechCubeD _ T (q+1) x = fun _ _ _ => 0) :
    ∃ y : NatCechCubeTotal (singularOpenCochains (F := K) X A') T q,
      natCechCubeD _ T q y = x := by
  let W := topCechUnion (maskedCechOpen X A' T)
  have hx' := congrArg (cechCubeToSupported X A' T) hx
  rw [cechCubeToSupported_D _ _ _ W (le_topCechUnion _)] at hx'
  have h0 : cechCubeToSupported (F := K) X A' T
      (fun _ _ _ => 0 : NatCechCubeTotal
      (singularOpenCochains (F := K) X A') T (q+2)) = fun _ _ _ _ => 0 := by
    funext p r h s
    change ((singularOpenCochains (F := K) X A').Dnat r).res _ 0 = 0
    exact map_zero _
  rw [h0] at hx'
  obtain ⟨y,hy⟩ := supportedCechStrand_exact_topological K T A' q hZ _ hx'
  refine ⟨supportedToCechCube X A' T y, ?_⟩
  apply_fun cechCubeToSupported X A' T using
    (fun a b h => by
      have hh := congrArg (supportedToCechCube X A' T) h
      simpa only [supportedToCechCube_cechCubeToSupported] using hh)
  rw [cechCubeToSupported_D _ _ _ W (le_topCechUnion _),
    cechCubeToSupported_supportedToCechCube,hy]


theorem intCechCube_exact_topological (A : J → Opens X) (S : Finset J)
    (q : ℕ) (hZ : selectedUnionVanishing (K := K) A S (q+1))
    (x : IntCechCubeTotal (singularOpenCochains (F := K) X A).toInteger S ((q+1:ℕ):ℤ))
    (hx : intCechCubeD _ S ((q+1:ℕ):ℤ) x = fun _ _ _ => 0) :
    ∃ y : IntCechCubeTotal (singularOpenCochains (F := K) X A).toInteger S (q:ℤ),
      intCechCubeD _ S (q:ℤ) y = x := by
  let D := singularOpenCochains (F := K) X A
  have hx' := congrArg (intCechToNat D S (q+2)) hx
  rw [intCechToNat_D] at hx'
  have h0 : intCechToNat D S (q+2) (fun _ _ _ => 0) = fun _ _ _ => 0 := by
    funext p r h
    change D.integerCubeGradeEquiv r rfl S ∅ (p+1) 0 = 0
    exact map_zero _
  have hx'' := hx'.trans h0
  obtain ⟨y,hy⟩ := natCechCube_exact_topological S A q hZ _ hx''
  refine ⟨natCechToInt D S q y, ?_⟩
  apply_fun intCechToNat D S (q+1) using
    (fun a b h => by
      have hh := congrArg (natCechToInt D S (q+1)) h
      simpa only [natCechToInt_intCechToNat] using hh)
  rw [intCechToNat_D, intCechToNat_natCechToInt,hy]


theorem shiftedIntCube_exact_topological (A : J → Opens X)
    (T R : Finset J) (hR : R=∅) {d : ℕ} (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) A T q)
    (n : ℤ) (hn : (d:ℤ) ≤ n) (hn0 : 0 < n)
    (x : ShiftedIntCubeTotal (singularOpenCochains (F := K) X A).toInteger T R n)
    (hx : ∀ p q h, shiftedIntCubeD _ T R n x p q h = 0) :
    ∃ y : ShiftedIntCubeTotal (singularOpenCochains (F := K) X A).toInteger T R (n-1),
      ∀ (p : ℕ) (q : ℤ) (h : (p:ℤ)+q=n),
        shiftedIntCubeD _ T R (n-1) y p q (by omega) = x p q h := by
  subst R
  have hk : ∃ k : ℕ, ((k+1:ℕ):ℤ)=n := by
    refine ⟨n.toNat-1, ?_⟩
    omega
  obtain ⟨k,rfl⟩ := hk
  have hx' : intCechCubeD _ T ((k+1:ℕ):ℤ) x = fun _ _ _ => 0 := by
    funext p q h
    exact hx p q h
  obtain ⟨y,hy⟩ := intCechCube_exact_topological A T k (hZ T (k+1) (by omega)) x hx'
  refine ⟨fun p q h => y p q (by omega), ?_⟩
  intro p q h
  have hh := congrFun (congrFun (congrFun hy p) q) (by omega)
  cases p <;> exact hh

omit [CharP K 2] in
/-- The zero-extended singular coefficient diagram has no
coefficient of the empty support, in every integer degree. -/
theorem singularOpenCochains_empty_topological (A : J → Opens X) (q : ℤ) :
    Subsingleton (((singularOpenCochains (F := K) X A).toInteger.D q).V ∅) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext k
  exact ((openIntersectionDiagram X K A).dualRestrictionDiagram_empty k).elim _ _

/-- The squarefree exterior-strand total differential is exact
above the Čech weight bound, including the explicit filling cochain. -/
theorem squarefreeStrand_exact_topological (A : J → Opens X)
    {d : ℕ} (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) A T q) (hd0 : 0<d)
    (a : J →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a=∅) (n : ℤ)
    (hn : (d:ℤ)<n+(a.support.card:ℤ))
    (x : (singularOpenCochains (F := K) X A).toInteger.StrandDiag a n)
    (hx : (singularOpenCochains (F := K) X A).toInteger.strandD a x.val=0) :
    ∃ y : (singularOpenCochains (F := K) X A).toInteger.StrandDiag a (n-1),
      (singularOpenCochains (F := K) X A).toInteger.strandD a y.val=x.val := by
  let D := (singularOpenCochains (F := K) X A).toInteger
  have h0 := singularOpenCochains_empty_topological (K := K) A
  let m := n+(a.support.card:ℤ)-1
  let z : ShiftedIntCubeTotal D a.support (RestrictionDiagram.repeatedSupport a) m :=
    strandToShiftedCube D a n x
  have hz : ∀ p q h, shiftedIntCubeD D a.support (RestrictionDiagram.repeatedSupport a) m z p q
      h = 0 := by
    intro p q h
    have hh := strandToShiftedCube_D D a ha h0 n x p q (by dsimp [m] at h; omega)
    have hzero : (⟨D.strandD a x.val,D.strandD_diag a n x.property⟩ : D.StrandDiag a (n+1))=0 :=
      Subtype.ext hx
    rw [hzero] at hh
    have hz0 : strandToShiftedCube D a (n+1) 0 p q (by dsimp [m] at h; omega) = 0 := by
      unfold strandToShiftedCube
      split_ifs <;> simp
    exact hh.symm.trans hz0
  obtain ⟨y,hy⟩ := shiftedIntCube_exact_topological A a.support
    (RestrictionDiagram.repeatedSupport a) ha hZ m (by dsimp [m]; omega) (by dsimp [m]; omega) z hz
  let y' : ShiftedIntCubeTotal D a.support (RestrictionDiagram.repeatedSupport a)
      ((n-1)+(a.support.card:ℤ)-1) := fun p q h => y p q (by dsimp [m]; omega)
  let y0 := shiftedCubeToStrand D a (n-1) y'
  refine ⟨y0, ?_⟩
  let z0 : D.StrandDiag a n := ⟨D.strandD a y0.val, by
    have h := D.strandD_diag a (n-1) y0.property
    intro e q hneq
    exact h e q (by omega)⟩
  have hh : strandToShiftedCube D a n z0 = strandToShiftedCube D a n x := by
    funext p q h
    have hh' := strandToShiftedCube_D D a ha h0 (n-1) y0 p q (by omega)
    have hy' : strandToShiftedCube D a (n-1) y0 = y' :=
      strandToShiftedCube_shiftedCubeToStrand D a (n-1) y'
    rw [hy'] at hh'
    have hy'' := hy p q (by dsimp [m]; omega)
    cases p
    · exact hh'.trans hy''
    · exact hh'.trans hy''
  have hh' := congrArg (shiftedCubeToStrand D a n) hh
  rw [shiftedCubeToStrand_strandToShiftedCube D a ha h0,
    shiftedCubeToStrand_strandToShiftedCube D a ha h0] at hh'
  exact congrArg Subtype.val hh'

/-- The squarefree multidegree total has zero cohomology above the
Euclidean weight bound. -/
theorem strandTotal_squarefree_acyclic_topological (A : J → Opens X)
    {d : ℕ} (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) A T q) (hd0 : 0<d)
    (a : J →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a=∅) (n : ℤ)
    (hn : (d:ℤ)<n+(a.support.card:ℤ)) :
    Subsingleton (((singularOpenCochains (F := K) X A).toInteger.strandTotal a).homology n) := by
  let D := (singularOpenCochains (F := K) X A).toInteger
  let L := D.strandTotal a
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z,rfl⟩ := L.moduleCat_homologyπ_surjective n x
  apply (L.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.up ℤ).prev n=n-1 by simp) _).mpr
  let x0 : L.X n := L.iCycles n z
  have hx := L.moduleCat_d_iCycles_apply n (n+1) z
  have hx' : D.strandD a x0.val=0 := (D.strandTotal_d_apply a rfl x0).symm.trans
    (congrArg (fun x : L.X (n+1) => x.val) hx)
  obtain ⟨y,hy⟩ := squarefreeStrand_exact_topological A hZ hd0 a ha n hn x0 hx'
  let y' : L.X (n-1) := y
  refine ⟨y',?_⟩
  apply L.moduleCat_iCycles_injective n
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  apply Subtype.ext
  change ((D.strandTotal a).d (n-1) n y).val = x0.val
  rw [D.strandTotal_d_apply a (by omega)]
  exact hy


/-- **Coordinate Koszul weight bound for open
families.** The total cohomology in internal degree N and cochain degree
n vanishes if N+n>d. Repeated multidegrees contract; squarefree
multidegrees are ordered Čech cochains of the corresponding
open union. No finite-dimensionality assumption on the singular
cochain spaces is needed. -/
theorem coordinateTotal_open_weight_acyclic_topological [Fintype J] (A : J → Opens X)
    {d : ℕ} (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) A T q) (hd0 : 0<d) (N : ℕ) (n : ℤ)
    (hn : (d:ℤ)<n+(N:ℤ)) :
    Subsingleton (((singularOpenCochains (F := K) X A).toInteger.linearKoszulBicomplex
      RestrictionDiagram.coordinateForms N).total.homology n) := by
  let D := (singularOpenCochains (F := K) X A).toInteger
  let : ∀ a : RestrictionDiagram.DegreeExponent (ι := J) N, Subsingleton
      ((D.strandTotal a.val).homology n) := fun a => by
    by_cases ha : RestrictionDiagram.repeatedSupport a.val = ∅
    · have hcard := RestrictionDiagram.degree_eq_card_support_of_squarefree ha
      exact strandTotal_squarefree_acyclic_topological A hZ hd0 a.val ha n
          (by have := a.property; omega)
    · exact D.strandTotal_repeated_acyclic a.val (Finset.nonempty_iff_ne_empty.mpr ha) n
  exact (D.coordinateTotalHomologyEquiv N n).injective.subsingleton



variable [Fintype J]

/-- The restriction cochains of the singular chains of the intersections, as an integer-graded
family. -/
abbrev topSource (A : J → Set X) (K : Type) [Field K] :=
  (singularRestrictionCochains X K A).toInteger

/-- The largest number of members of the family with a common point. -/
def topDepth (A : J → Set X) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset J => (familyIntersection X A S).Nonempty).sup Finset.card

omit [LinearOrder J] in
theorem topDepth_le (A : J → Set X) : topDepth A ≤ Fintype.card J := by
  classical
  apply Finset.sup_le
  intro S _
  exact Finset.card_le_univ _

omit [LinearOrder J] in
theorem card_le_topDepth (A : J → Set X) (S : Finset J)
    (hS : (familyIntersection X A S).Nonempty) : S.card ≤ topDepth A := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩

/-- The sets of `d + 1` indices whose members have a common point. -/
def topFaces (A : J → Set X) (d : ℕ) : Finset (Finset J) := by
  classical
  exact Finset.univ.filter fun S => S.card=d+1 ∧ (familyIntersection X A S).Nonempty

omit [LinearOrder J] in
theorem exists_topDepth [Nonempty X] (A : J → Set X) :
    ∃ S : Finset J, (familyIntersection X A S).Nonempty ∧ S.card=topDepth A := by
  classical
  let s := Finset.univ.filter fun S : Finset J => (familyIntersection X A S).Nonempty
  have hs : s.Nonempty := ⟨∅,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [familyIntersection]⟩⟩
  obtain ⟨S,hS,he⟩ := Finset.exists_mem_eq_sup s hs Finset.card
  exact ⟨S,(Finset.mem_filter.mp hS).2,he.symm⟩

omit [CharP K 2] [Fintype J] in
theorem topSource_support_high_zero (A : J → Set X) (d : ℕ) (hd0 : 0 < d)
    (hZ : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, d ≤ q →
        Subsingleton (intersectionHomology X K A S q))
    (S : Finset J) (q : ℤ) (hq : (d:ℤ) ≤ q) :
    Subsingleton (((topSource A K).supportComplex S).homology q) := by
  let D := singularIntersectionDiagram X K A
  let hdd := singularBoundary_comp X K
  change Subsingleton ((D.supportDualComplex hdd S).homology q)
  by_cases hs : S = ∅
  · subst S
    exact D.subsingleton_supportDualHomology_empty hdd q
  · have hq' : (q.toNat:ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hq']
    have h : Subsingleton (intersectionHomology X K A S q.toNat) := hZ S hs q.toNat (by omega)
    have hH : Subsingleton (D.homologySpace S q.toNat) :=
      (intersectionHomologyEquiv X K A S q.toNat).injective.subsingleton
    have hDual : Subsingleton (Module.Dual K (D.homologySpace S q.toNat)) := by
      refine ⟨fun f g => LinearMap.ext ?_⟩
      intro x
      rw [hH.elim x 0,map_zero,map_zero]
    exact (D.supportDualHomologyEquiv hdd S hs q.toNat).injective.subsingleton

omit [LinearOrder J] in
theorem topSupportedSingularChains_empty (X : TopCat.{0}) (K : Type) [Field K] (q : ℕ) :
    supportedSingularChains X K (∅ : Set X) q = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  rw [Submodule.mem_bot]
  apply Finsupp.ext
  intro σ
  by_contra hσ
  have hs : σ ∈ z.support := Finsupp.mem_support_iff.mpr hσ
  have hx := (Finsupp.mem_supported K _).mp hz hs
  obtain ⟨x⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (q+1))) := inferInstance
  exact hx ⟨x,rfl⟩

omit [CharP K 2] in
theorem topSource_support_zero_above_depth (A : J → Set X) (S : Finset J)
    (hS : topDepth A < S.card) (q : ℤ) :
    Subsingleton (((topSource A K).D q).V S) := by
  let D := singularIntersectionDiagram X K A
  have hempty : familyIntersection X A S = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact (not_le.mpr hS) (card_le_topDepth A S h)
  have hz (k : ℕ) : D.effectiveSpace S k = ⊥ := by
    by_cases hs : S = ∅
    · simp [hs,SubchainDiagram.effectiveSpace]
    · simp only [SubchainDiagram.effectiveSpace, ite_eq_right hs]
      change supportedSingularChains X K (familyIntersection X A S) k = ⊥
      rw [hempty,topSupportedSingularChains_empty]
  have hh (k : ℕ) : Subsingleton (Module.Dual K (D.effectiveSpace S k)) := by
    have h : Subsingleton (D.effectiveSpace S k) := by rw [hz]; infer_instance
    exact ⟨fun f g => LinearMap.ext fun x => by rw [h.elim x 0,map_zero,map_zero]⟩
  refine ⟨fun x y => Subtype.ext (funext fun k => (hh k).elim (x.val k) (y.val k))⟩

theorem topSource_vandermonde_weight (U : J → Opens X)
    (d : ℕ) (hd0 : 0 < d)
    (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) U T q)
    (hI : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, d ≤ q →
        Subsingleton (intersectionHomology X K (fun i => (U i : Set X)) S q))
    (a : J → K) (ha : Function.Injective a) (N : ℕ) (q : ℤ) (hwt : (d:ℤ) < N+q) :
    Subsingleton (((topSource (fun i => (U i : Set X)) K).linearKoszulBicomplex
      (vandermondeRows a (topDepth (fun i => (U i : Set X)))) N).total.homology q) := by
  apply (topSource (fun i => (U i : Set X)) K).vandermonde_weight_acyclic ha (topDepth_le _)
    (Q := (d:ℤ)-1) (d:ℤ)
  · intro q S hs
    exact topSource_support_zero_above_depth _ S hs q
  · intro S q hq
    exact topSource_support_high_zero _ d hd0 hI S q (by omega)
  · intro N q hw
    exact coordinateTotal_open_weight_acyclic_topological U hZ hd0 N q (by omega)
  · exact hwt

open TopComb.AlgebraicHelly.ShatterRestrictionCochains

section Bottom
variable {I : Type} [Fintype I] [DecidableEq I]
variable (K) in
theorem topSource_leftmost_zero (U : J → Set X) (b : I → J → K)
    (N : ℕ) (q : ℤ) :
    Subsingleton ((((topSource U K).koszulSpectralOne b N).page 1).X (-(N:ℤ),q)) := by
  let C := topSource U K
  let D := singularIntersectionDiagram (X) K U
  let hdd := singularBoundary_comp (X) K
  let e := C.firstPageSupportEquiv b N N 0 (Nat.add_zero N) q
  have h (a : KoszulCoefficientIndex I J N 0) : a.2.1.support = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hp : 0 < a.2.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : a.2.1 i ≤ a.2.1.degree := Finsupp.le_degree _ _
    rw [a.2.2] at hle
    omega
  have hh : ∀ a : KoszulCoefficientIndex I J N 0,
      Subsingleton ((C.supportComplex a.2.1.support).homology q) := by
    intro a
    rw [h a]
    exact D.subsingleton_supportDualHomology_empty hdd q
  let : Subsingleton (∀ a : KoszulCoefficientIndex I J N 0,
      (C.supportComplex a.2.1.support).homology q) := ⟨fun x y => funext fun a => (hh a).elim _ _⟩
  exact e.injective.subsingleton



variable (K) in
theorem topSourcePageZero_of_totalZero (U : J → Set X) (b : I → J → K) (d : ℕ)
    (hz : Subsingleton (((topSource U K).linearKoszulBicomplex b (d+1)).total.homology 0)) :
    Subsingleton ((((topSource U K).koszulSpectralOne b (d+1)).page (shatterPageNumber 1 d)
        (shatterPageNumber_ge _ _)).X (0,0)) := by
  let C := topSource U K
  let N := d+1
  let B := C.linearKoszulBicomplex b N
  let G := B.filtration
  let E := C.koszulSpectralOne b N
  have hfin := C.linearKoszulBicomplex_filtration_finite b N
  let r : ℤ := N
  have hr : 1 ≤ r := by dsimp [r,N]; omega
  have hp : (ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev (0,0) = (-r,r-1) := by
    apply ComplexShape.prev_eq'
    change (-r,r-1)+(r,1-r) = (0,0)
    exact Prod.ext (by change -r+r=0; omega) (by change r-1+(1-r)=0; omega)
  have hprev : Subsingleton ((E.page r hr).X ((ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev
      (0,0))) := by
    rw [hp]
    let : Subsingleton ((E.page 1).X (-r,r-1)) :=
      topSource_leftmost_zero K U b N (r-1)
    exact shatter_subsingleton_spectral_from_start E r hr (-r,r-1)
  have hin : (E.page r hr).d ((ComplexShape.up' ((r,1-r) : ℤ × ℤ)).prev (0,0)) (0,0) = 0 := by
    apply ModuleCat.hom_ext
    ext x
    rw [show x = 0 from hprev.elim _ _,map_zero]
    rfl
  let H := G.homologySub 0 0
  let H' := G.homologySub 1 0
  let : Subsingleton H := by
    exact Subtype.val_injective.subsingleton
  let : Subsingleton (H ⧸ H'.submoduleOf H) := inferInstance
  let e := hfin.gradedEquiv (r+1) (by omega) 0 0 0 rfl
    (by dsimp [r,N]; omega) (by dsimp [r,N]; omega)
  let : Subsingleton ((E.page (r+1) (by omega)).X (0,0)) := e.injective.subsingleton
  have h := (shatterPageQuotient_injective E r hr (0,0)
      (C.koszulSpectralOne_noOutgoing b N r hr) hin).subsingleton
  change Subsingleton ((E.page (shatterPageNumber 1 d) _).X (0,0))
  exact shatter_pageZero_congr E hr _ (by
    rw [shatterPageNumber_eq]
    dsimp [r,N]
    omega) (0,0) h


end Bottom
section Support

omit [CharP K 2] [Fintype J] in
theorem topSource_finite (A : J → Set X)
    (hf : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, Module.Finite K (intersectionHomology X K A S q))
    (S : Finset J) (q : ℤ) :
    Module.Finite K (((topSource A K).supportComplex S).homology q) := by
  let D := singularIntersectionDiagram X K A
  have hdd := singularBoundary_comp X K
  change Module.Finite K ((D.supportDualComplex hdd S).homology q)
  by_cases hq : q < 0
  · have := D.subsingleton_supportDualHomology_negative hdd S q hq
    infer_instance
  · have hq' : (q.toNat:ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hq']
    by_cases hs : S = ∅
    · subst S
      have := D.subsingleton_supportDualHomology_empty hdd (q.toNat:ℤ)
      infer_instance
    · let _ := hf S hs q.toNat
      let _ : Module.Finite K (D.homologySpace S q.toNat) :=
        (intersectionHomologyEquiv X K A S q.toNat).symm.finiteDimensional
      exact (D.supportDualHomologyEquiv hdd S hs q.toNat).symm.finiteDimensional

omit [CharP K 2] [Fintype J] in
theorem topSource_finrank (A : J → Set X) (S : Finset J) (hs : S ≠ ∅) (q : ℕ)
    [Module.Finite K (intersectionHomology X K A S q)] :
    Module.finrank K (((topSource A K).supportComplex S).homology (q:ℤ)) =
      Module.finrank K (intersectionHomology X K A S q) := by
  let D := singularIntersectionDiagram X K A
  have hdd := singularBoundary_comp X K
  let _ : Module.Finite K (D.homologySpace S q) :=
    (intersectionHomologyEquiv X K A S q).symm.finiteDimensional
  change Module.finrank K ((D.supportDualComplex hdd S).homology (q:ℤ)) = _
  rw [(D.supportDualHomologyEquiv hdd S hs q).finrank_eq, Subspace.dual_finrank_eq,
    (intersectionHomologyEquiv X K A S q).finrank_eq]

omit [CharP K 2] in
theorem topSource_positive (A : J → Set X)
    (hf : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, Module.Finite K (intersectionHomology X K A S q))
    (S : Finset J) (hs : S ≠ ∅) (hS : (familyIntersection X A S).Nonempty) :
    1 ≤ Module.finrank K (((topSource A K).supportComplex S).homology 0) := by
  let D := singularIntersectionDiagram X K A
  let _ : Module.Finite K ((D.supportDualComplex (singularBoundary_comp X K) S).homology 0) :=
    topSource_finite A hf S 0
  let E := witnessSubchainDiagram X K A
  have hDE : ∀ U q, E.V U q ≤ D.V U q := witnessSubchainDiagram_le X K A
  have h := finrank_supportMap_witness X K A hDE S hs hS
  exact h.trans (LinearMap.finrank_range_le _)

/-- The identity morphism of restriction cochains. -/
def cochainId (C : ShatterRestrictionCochains J K) : ShatterRestrictionCochains.Hom C C where
  app q := RestrictionDiagram.Hom.id (C.D q)
  comm q := by
    apply ShatterNatRestrictionCochains.restrictionHom_ext
    intro S
    rfl

omit [CharP K 2] [LinearOrder J] [Fintype J] in
theorem cochainId_supportMap (C : ShatterRestrictionCochains J K) (S : Finset J) :
    (cochainId C).supportMap S = 𝟙 _ := by
  ext q : 1
  rfl

omit [CharP K 2] [LinearOrder J] [Fintype J] in
theorem cochainId_supportRank (C : ShatterRestrictionCochains J K) (S : Finset J) (q : ℤ) :
    Module.finrank K (LinearMap.range (homologyMap ((cochainId C).supportMap S) q).hom) =
      Module.finrank K ((C.supportComplex S).homology q) := by
  rw [cochainId_supportMap,homologyMap_id]
  change Module.finrank K (LinearMap.range LinearMap.id) = _
  exact LinearMap.finrank_range_of_inj Function.injective_id

omit [LinearOrder J] [CharP K 2] [Fintype J] in
theorem cochainId_supportComposite
    (C : ShatterRestrictionCochains J K) (d : ℕ) (S : Finset J) :
    supportComposite (fun _ => C) (fun _ => cochainId C) C d (cochainId C) S =
      LinearMap.id := by
  let g (_n : ℕ) : (C.supportComplex S) ⟶ (C.supportComplex S) := 𝟙 _
  rw [supportComposite_eq_of_tower _ _ _ _ _ _ g (by rfl)]
  · rw [cochainId_supportMap,show g d=𝟙 _ from rfl,Category.id_comp,homologyMap_id]
    rfl
  · intro n
    rw [cochainId_supportMap]
    simp [g]

/-- **The number of intersecting `(d + 1)`-element subfamilies** of a family of open sets whose
selected unions and nonempty intersections have no homology in the degrees `q ≥ d`. -/
theorem top_open_faces_bound (U : J → Opens X) (d B : ℕ) (hd0 : 0 < d)
    (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) U T q)
    (hI : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, d ≤ q →
        Subsingleton (intersectionHomology X K (fun i => (U i : Set X)) S q))
    (hf : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ,
        Module.Finite K (intersectionHomology X K (fun i => (U i : Set X)) S q))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, S.card+q ≤ d →
      Module.finrank K (intersectionHomology X K (fun i => (U i : Set X)) S q) ≤ B)
    (a : J → K) (ha : Function.Injective a) :
    (topFaces (fun i => (U i : Set X)) d).card ≤
      ∑ j ∈ Finset.range d, (topDepth (fun i => (U i : Set X))).choose (j+1) * B *
          (Fintype.card J)^(d-j) := by
  classical
  let A : J → Set X := fun i => (U i : Set X)
  let C := topSource A K
  let b := vandermondeRows a (topDepth A)
  have hz := topSourcePageZero_of_totalZero K A b d
      (topSource_vandermonde_weight U d hd0 hZ hI a ha (d+1) 0 (by omega))
  have H := shatter_actual_faces_bound (fun _ => C) (fun _ => cochainId C) C b d (cochainId C)
      (topFaces A d)
  have h : ∀ S ∈ topFaces A d, S.card=d+1 ∧ (familyIntersection X A S).Nonempty :=
    fun S hS => (Finset.mem_filter.mp hS).2
  have hpositive : ∀ S ∈ topFaces A d, 1 ≤ Module.finrank K
      (LinearMap.range (supportComposite (fun _ => C) (fun _ => cochainId C) C d
          (cochainId C) S)) := by
    intro S hS
    have hs : S ≠ ∅ := by
      intro he
      have := (h S hS).1
      rw [he,Finset.card_empty] at this
      omega
    rw [cochainId_supportComposite]
    rw [LinearMap.finrank_range_of_inj Function.injective_id]
    exact topSource_positive A hf S hs (h S hS).2
  have hfinite (S : Finset J) (q : ℤ) := topSource_finite A hf S q
  have hrank (j : ℕ) (hj : j < d) (S : Finset J) (hS : S.card+j ≤ d) :
      Module.finrank K (LinearMap.range (homologyMap ((cochainId C).supportMap S)
          (j:ℤ)).hom) ≤ B := by
    rw [cochainId_supportRank]
    by_cases hs : S=∅
    · subst S
      have : Subsingleton ((C.supportComplex ∅).homology (j:ℤ)) :=
        (singularIntersectionDiagram X K A).subsingleton_supportDualHomology_empty
            (singularBoundary_comp X K) (j:ℤ)
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    · let _ := hf S hs j
      rw [topSource_finrank A S hs j]
      exact hB S hs j hS
  simpa only [Fintype.card_fin] using (H (fun S hS => (h S hS).1) hpositive (fun _ => hfinite)
      hfinite hz B hrank)


/-- **Fractional Helly theorem** for a family of open sets whose selected unions and nonempty
intersections have no homology in the degrees `q ≥ d`, with Betti numbers at most `B` in the
degrees `q` with `|S| + q ≤ d`. -/
theorem top_open_fractionalHelly [Nonempty X] (U : J → Opens X) (d B : ℕ)
    (hd0 : 0 < d) (hBpos : 0 < B)
    (hZ : ∀ T q, d ≤ q → selectedUnionVanishing (K := K) U T q)
    (hI : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, d ≤ q →
        Subsingleton (intersectionHomology X K (fun i => (U i : Set X)) S q))
    (hf : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ,
        Module.Finite K (intersectionHomology X K (fun i => (U i : Set X)) S q))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, S.card+q ≤ d →
      Module.finrank K (intersectionHomology X K (fun i => (U i : Set X)) S q) ≤ B)
    (a : J → K) (ha : Function.Injective a) (α : ℝ) (hα : 0 ≤ α)
    (hn : 2*(d+1) ≤ Fintype.card J)
    (hfaces : α * ((Fintype.card J).choose (d+1) : ℝ) ≤
        (topFaces (fun i => (U i : Set X)) d).card) :
    ∃ S : Finset J, (familyIntersection X (fun i => (U i : Set X)) S).Nonempty ∧
      α * (Fintype.card J) ≤ (B:ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  let A : J → Set X := fun i => (U i : Set X)
  obtain ⟨S,hS,he⟩ := exists_topDepth A
  refine ⟨S,hS,?_⟩
  rw [he]
  apply shatter_fractional_depth _ _ d B (topFaces A d).card α hd0 hn (topDepth_le A)
      hBpos hα hfaces
  simpa only [Nat.mul_assoc] using top_open_faces_bound U d B hd0 hZ hI hf hB a ha

end Support

end TopComb.BoundaryMinor

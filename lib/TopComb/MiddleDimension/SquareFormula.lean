module

public import TopComb.MiddleDimension.PairDifferences
public import TopComb.MiddleDimension.TubeComplement

@[expose] public section

/-!
# The cup product and the tube of an embedded sphere

Let `φ` be the tube of an embedded sphere `Sᵐ → X × ℝ`, `m` even, and let `U` be the complement of
the core. For a number `t` such that the tube does not meet `X × t` let `iₜ : X → U` be the map `x ↦
(x, t)`. If the tube does not meet `A × ℝ`, the maps `iₛ` and `iₜ` are homotopic on `A`, and the
difference of the images of a class `w ∈ H₂ₘ(X, A; ℤ)` comes from the linking torus `Sᵐ × Sᵐ`. So
the products `⟨a ⌣ b, w⟩` over the two slices differ by an integral multiple of `⟨a, μ⟩ ⟨b, σ⟩ + ⟨a,
σ⟩ ⟨b, μ⟩`, where `σ` is the class of the parallel sphere and `μ` is the class of the linking
sphere.

* `TopComb.MiddleDimension.parallelClass`, `TopComb.MiddleDimension.linkClass`: the classes `σ`,
  `μ`;
* `TopComb.MiddleDimension.exists_slice_sub`: the difference of the products.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology TopologicalSpace Metric Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.FramedSurgery

namespace TopComb.MiddleDimension

section Products

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y} {p q n : ℕ}

theorem absEval_leftCup (h : p + q = n) (v : AbsHomology X n) (a : PairH k X A p)
    (b : AbsH k X q) :
    absEval v (toAbs A n (leftCup A h a b)) = absEval v (cohomologyCup h (toAbs A p a) b) := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨ψ, hψ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) b
  exact (absEval_eq (relRepresents_leftCup hφ hψ h).represents v).trans
    (absEval_eq (hφ.represents.cup hψ h) v).symm

theorem pairPull_leftCup (f : C(X, Y)) (hf : MapsTo f A B) (h : p + q = n + 1)
    (a : PairH k Y B p) (b : AbsH k Y q) :
    pairPull f hf (n + 1) (leftCup B h a b) = leftCup A h (pairPull f hf p a) (absPull f q b) := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨ψ, hψ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) b
  exact relRepresents_unique ((relRepresents_leftCup hφ hψ h).push (TopCat.ofHom f) hf)
    (relRepresents_leftCup (hφ.push (TopCat.ofHom f) hf) (hψ.push (TopCat.ofHom f)) h)

/-- The value `⟨a ⌣ b, w⟩` for `w ∈ H₂ₘ(X, A; ℤ)`, `m = n + 2`. -/
def cupEval (w : PairHomology X A (n + 2 + (n + 1) + 1)) (a : PairH k X A (n + 2))
    (b : AbsH k X (n + 2)) : k := pairEval w (leftCup A (two_mul_add_two n) a b)

end Products

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
  [ChartedSpace E (X × ℝ)] {n : ℕ}
  {φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ}
  (h : IsSphereTube (E := E) φ) {A : Set X}

/-- The map `x ↦ (x, t)` to the complement of the core, if the tube does not meet `X × t`. -/
def slice (t : ℝ) (ht : ∀ p, (φ p).2 ≠ t) : C(X, h.compl) :=
  ⟨fun x ↦ ⟨(x, t), h.mem_compl_of_notMem_range fun ⟨p, hp⟩ ↦ ht p (congrArg Prod.snd hp)⟩,
    by fun_prop⟩

/-- The projection of the complement of the core to `X`. -/
def proj : C(h.compl, X) := ContinuousMap.fst.comp h.val

/-- The part of the complement of the core over `A`. -/
abbrev over (A : Set X) : Set h.compl := proj h ⁻¹' A

theorem proj_slice {t : ℝ} (ht : ∀ p, (φ p).2 ≠ t) : (proj h).comp (slice h t ht) = .id X := rfl

theorem mapsTo_slice {t : ℝ} (ht : ∀ p, (φ p).2 ≠ t) : MapsTo (slice h t ht) A (over h A) :=
  fun _ hx ↦ hx

theorem mem_compl_of_fst (hA : ∀ p, (φ p).1 ∉ A) {z : X × ℝ} (hz : z.1 ∈ A) : z ∈ h.compl :=
  h.mem_compl_of_notMem_range fun ⟨p, hp⟩ ↦ hA p (hp ▸ hz)

/-- The slice over `A`. -/
def sliceOver (hA : ∀ p, (φ p).1 ∉ A) (t : ℝ) : C(A, over h A) :=
  ⟨fun x ↦ ⟨⟨(x, t), mem_compl_of_fst h hA x.2⟩, x.2⟩, by fun_prop⟩

theorem homotopic_sliceOver (hA : ∀ p, (φ p).1 ∉ A) (s t : ℝ) :
    (sliceOver h hA s).Homotopic (sliceOver h hA t) :=
  ⟨{ toFun := fun p ↦ ⟨⟨(p.2, (1 - (p.1 : ℝ)) * s + p.1 * t), mem_compl_of_fst h hA p.2.2⟩, p.2.2⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by simp; rfl)))
     map_one_left := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by simp; rfl))) }⟩

theorem subsingleton_over (hA : ∀ p, (φ p).1 ∉ A) {j : ℕ} (hj : Subsingleton (AbsHomology A j)) :
    Subsingleton (AbsHomology (over h A) j) := by
  refine ⟨fun a b ↦ ?_⟩
  let r : C(over h A, A) := ⟨fun z ↦ ⟨proj h z, z.2⟩, by fun_prop⟩
  have h1 : ((sliceOver h hA 0).comp r).Homotopic (.id _) :=
    ⟨{ toFun := fun p ↦ ⟨⟨((p.2 : h.compl).1.1, p.1 * (p.2 : h.compl).1.2),
          mem_compl_of_fst h hA p.2.2⟩, p.2.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by simp; rfl)))
       map_one_left := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))) }⟩
  have h2 := homology_eq_zero_of_retract h1 (n := j) fun u ↦ Subsingleton.elim u 0
  rw [h2 a, h2 b]

/-- The class of the sphere `x ↦ φ(x, y)` in the complement of the core. -/
def parallelClass : AbsHomology h.compl (n + 2) := homMap (link h) (n + 2) (firstSphere n)

/-- The class of the sphere `y ↦ φ(x, y)` in the complement of the core. -/
def linkClass : AbsHomology h.compl (n + 2) := homMap (link h) (n + 2) (secondSphere n)

theorem homMap_proj_linkClass : homMap (proj h) (n + 2) (linkClass h) = 0 := by
  have h1 : ((proj h).comp ((link h).comp
      ((ContinuousMap.const _ (pole _)).prodMk (.id _)))).Homotopic
        (.const _ (φ (pole _, 0)).1) :=
    ⟨{ toFun := fun p ↦ (φ (pole _, (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ _))).1
       continuous_toFun := continuous_fst.comp (h.continuous.comp (by fun_prop))
       map_zero_left := fun x ↦ by
        change (φ (_, (1 - (0 : ℝ)) • _)).1 = (φ _).1
        rw [sub_zero, one_smul]
        rfl
       map_one_left := fun x ↦ by
        change (φ (_, (1 - (1 : ℝ)) • _)).1 = (φ _).1
        rw [sub_self, zero_smul] }⟩
  rw [linkClass, secondSphere, ← homMap_comp, ← homMap_comp, homMap_eq_of_homotopic h1,
    homMap_const (by omega)]

omit [T2Space X] in
theorem subsingleton_homology_prod_real {j : ℕ} (hj : Subsingleton (AbsHomology X j)) :
    Subsingleton (AbsHomology (X × ℝ) j) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : (((ContinuousMap.id X).prodMk (.const X (0 : ℝ))).comp ContinuousMap.fst).Homotopic
      (.id (X × ℝ)) :=
    ⟨{ toFun := fun p ↦ (p.2.1, p.1 * p.2.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ Prod.ext rfl (by simp)
       map_one_left := fun x ↦ Prod.ext rfl (by simp) }⟩
  have h2 := homology_eq_zero_of_retract h1 (n := j) fun u ↦ Subsingleton.elim u 0
  rw [h2 a, h2 b]

/-- **The difference of two slices.** Let the tube be disjoint from `X × s`, `X × t` and `A × ℝ`,
let `w ∈ H₂ₘ(X, A; ℤ)`, `m = n + 2` even, and let `H₂ₘ(X; ℤ) = 0`. The products over the two slices
differ by an integral multiple of the product on `Sᵐ × Sᵐ`. -/
theorem exists_slice_sub (hn : Even n) (hA : ∀ p, (φ p).1 ∉ A) {s t : ℝ} (hs : ∀ p, (φ p).2 ≠ s)
    (ht : ∀ p, (φ p).2 ≠ t) (hX : Subsingleton (AbsHomology X (n + 2 + (n + 2))))
    (w : PairHomology X A (n + 2 + (n + 1) + 1)) :
    ∃ ε : ℤ, (∀ (a : PairH ℤ h.compl (over h A) (n + 2)) (b : AbsH ℤ h.compl (n + 2)),
      cupEval w (pairPull (slice h s hs) (mapsTo_slice h hs) (n + 2) a)
          (absPull (slice h s hs) (n + 2) b) -
        cupEval w (pairPull (slice h t ht) (mapsTo_slice h ht) (n + 2) a)
          (absPull (slice h t ht) (n + 2) b) =
      ε * (absEval (parallelClass h) (toAbs _ _ a) * absEval (linkClass h) b +
        absEval (linkClass h) (toAbs _ _ a) * absEval (parallelClass h) b)) ∧
      ((∃ e : PairH (ZMod 2) h.compl (over h A) (n + 2 + (n + 1) + 1),
        pairEval (k := ZMod 2) w
            (pairPull (slice h s hs) (mapsTo_slice h hs) (n + 2 + (n + 1) + 1) e) ≠
          pairEval (k := ZMod 2) w
            (pairPull (slice h t ht) (mapsTo_slice h ht) (n + 2 + (n + 1) + 1) e)) →
        Odd ε) := by
  obtain ⟨v, hv⟩ := exists_toPair_eq_sub (n := n + 2 + (n + 1)) (mapsTo_slice h hs)
    (mapsTo_slice h ht) (f' := sliceOver h hA s) (g' := sliceOver h hA t) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (homotopic_sliceOver h hA s t) w
  have key {k : Type} [CommRing k] (e : PairH k h.compl (over h A) (n + 2 + (n + 1) + 1)) :
      pairEval w (pairPull (slice h s hs) (mapsTo_slice h hs) (n + 2 + (n + 1) + 1) e) -
        pairEval w (pairPull (slice h t ht) (mapsTo_slice h ht) (n + 2 + (n + 1) + 1) e) =
      absEval v (toAbs _ _ e) := by
    rw [pairEval_pairPull, pairEval_pairPull, ← pairEval_sub, ← hv]
    exact pairEval_toPair v e
  obtain ⟨y, rfl⟩ := exists_homMap_link h v
    ((subsingleton_homology_prod_real hX).elim _ _)
  obtain ⟨ε, h1, h2⟩ := exists_sphere_prod_form hn y
  refine ⟨ε, fun a b ↦ ?_, fun ⟨e, he⟩ ↦ h2 ⟨absPull (link h) _ (toAbs _ _ e), ?_⟩⟩
  · have h3 := absEval_leftCup (two_mul_add_two n) (homMap (link h) (n + 2 + (n + 1) + 1) y) a b
    refine Eq.trans (congrArg₂ (· - ·) ?_ ?_)
      ((key (leftCup _ (two_mul_add_two n) a b)).trans (h3.trans ?_))
    · exact congrArg (pairEval w) (pairPull_leftCup _ _ _ a b).symm
    · exact congrArg (pairEval w) (pairPull_leftCup _ _ _ a b).symm
    · refine (absEval_homMap (link h) y _).trans ?_
      refine (congrArg (absEval y)
        (cohomologyMap_cup (TopCat.ofHom (link h)) (two_mul_add_two n) _ _)).trans ?_
      refine (h1 _ _).trans ?_
      have h4 (v) (c : AbsH ℤ h.compl (n + 2)) := absEval_homMap (link h) v c
      rw [parallelClass, linkClass, h4, h4, h4, h4]
  · rw [← absEval_homMap]
    exact fun h3 ↦ he (sub_eq_zero.1 ((key e).trans h3))

end TopComb.MiddleDimension

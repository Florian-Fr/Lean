module

public import Trapezoid.ParameterSphere
public import Trapezoid.Collision
public import Trapezoid.Hopf
public import Trapezoid.HopfThree

@[expose] public section

/-! # The two- and three-factor configuration tests

The two parameter points are antipodes on a small sphere inside
`(0,1) × F₂(ℝᵈ)`. Reversing the first sphere interchanges the weighted
chords. Reversing any auxiliary sphere reverses both chords.
-/

noncomputable section

namespace Trapezoid

open Function Topology TopComb.Examples
open TopComb (DisjointBits)

variable {d n : ℕ} {Z : Type*}

/-- The antipodal pairs of the small sphere yield the equivariant embedding into
`F₂((0,1) × F₂(ℝᵈ))` used in Corollary 7. -/
theorem exists_configurationPairSphere {d : ℕ} (hd : 0 < d) :
    ∃ e : Sphere (2 * d) → F₂ (Set.Ioo (0 : ℝ) 1 × F₂ (E d)),
      IsEmbedding e ∧ ∀ x, e (-x) = swap (e x) := by
  obtain ⟨h, embedded, valid⟩ := exists_parameterSphere hd
  let X := Set.Ioo (0 : ℝ) 1 × F₂ (E d)
  let H : Sphere (2 * d) → X := fun x => (⟨(h x).1, (valid x).1⟩, ⟨(h x).2, (valid x).2⟩)
  have Hcont : Continuous H :=
    (embedded.continuous.fst.subtype_mk _).prodMk (embedded.continuous.snd.subtype_mk _)
  have Hinj : Injective H := fun _ _ eq =>
    embedded.injective (congrArg (fun p : X => (p.1.val, p.2.val)) eq)
  let e : Sphere (2 * d) → F₂ X := fun x =>
    ⟨(H x, H (-x)), fun eq => ne_neg_of_mem_unit_sphere ℝ x (Hinj eq)⟩
  have econt : Continuous e := (Hcont.prodMk (Hcont.comp continuous_neg)).subtype_mk _
  have einj : Injective e := fun _ _ eq => Hinj (congrArg (fun p : F₂ X => p.val.1) eq)
  exact ⟨e, (econt.isClosedEmbedding einj).isEmbedding, fun x => Subtype.ext (by simp [e, swap])⟩

/-- The test map restricted to antipodal pairs in the parameter sphere. -/
private def antipodalTest (f : E d → E n) (B : Z → E d → E d)
    (h : Sphere (2 * d) → Parameters d) (u : Sphere (2 * d) × Z) : E n :=
  testMap f B (h u.1) (h (-u.1)) u.2

private theorem continuous_weightedChord {W : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {f : E d → E n} {B : Z → E d → E d} (hf : Continuous f) (hB : Continuous (uncurry B))
    {a : W → Parameters d} (ha : Continuous a) {z : W → Z} (hz : Continuous z) :
    Continuous (fun w => weightedChord f B (a w) (z w)) := by
  have center := ha.snd.fst.add ha.snd.snd
  have displacement := hB.comp (hz.prodMk (ha.snd.fst.sub ha.snd.snd))
  exact ha.fst.smul ((hf.comp (center.add displacement)).sub (hf.comp (center.sub displacement)))

private theorem continuous_antipodalTest [TopologicalSpace Z] {f : E d → E n}
    {B : Z → E d → E d} {h : Sphere (2 * d) → Parameters d}
    (hf : Continuous f) (hB : Continuous (uncurry B)) (hh : Continuous h) :
    Continuous (antipodalTest f B h) :=
  (continuous_weightedChord hf hB (hh.comp continuous_fst) continuous_snd).sub
    (continuous_weightedChord hf hB (hh.comp continuous_fst.neg) continuous_snd)

private theorem antipodalTest_from_neg {f : E d → E n} {B : Z → E d → E d}
    {h : Sphere (2 * d) → Parameters d} (u : Sphere (2 * d)) (z : Z) :
    antipodalTest f B h (-u, z) = -antipodalTest f B h (u, z) := by
  simp only [antipodalTest, testMap, neg_neg, neg_sub]

private theorem antipodalTest_aux_neg {f : E d → E n} {B : Z → E d → E d}
    {h : Sphere (2 * d) → Parameters d} (u : Sphere (2 * d)) {z z' : Z}
    (reverse : ∀ x, B z' x = -(B z x)) :
    antipodalTest f B h (u, z') = -antipodalTest f B h (u, z) := by
  have flip (a : Parameters d) : weightedChord f B a z' = -weightedChord f B a z := by
    simp only [weightedChord, reverse, sub_neg_eq_add, ← sub_eq_add_neg, ← smul_neg, neg_sub]
  simp only [antipodalTest, testMap, flip, neg_sub_neg, neg_sub]

private theorem geometry_of_test_zero {f : E d → E n} {B : Z → E d → E d}
    {h : Sphere (2 * d) → Parameters d} (hf : Injective f) (hi : ∀ z, Injective (B z))
    (h0 : ∀ z, B z 0 = 0) (hh : Injective h)
    (valid : ∀ u, (h u).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (h u).2.1 ≠ (h u).2.2)
    {u : Sphere (2 * d) × Z} (zero : antipodalTest f B h u = 0) :
    InscribesTrapezoid f ∨ ThreeCollinear f :=
  lemma5 hf (hi _) (h0 _) (valid u.1).1.1 (valid (-u.1)).1.1 (valid u.1).2 (valid (-u.1)).2
    (fun eq => ne_neg_of_mem_unit_sphere ℝ u.1 (hh eq)) zero

/-- Two-factor test, at the exact target dimension of Theorem 1. -/
theorem trapezoid_of_oddFamily {d q : ℕ} (hd : 0 < d) (bits : DisjointBits (2 * d) q)
    (B : Sphere q → E d → E d) (hB : Continuous (uncurry B)) (hi : ∀ z, Injective (B z))
    (h0 : ∀ z, B z 0 = 0) (ho : ∀ z x, B (-z) x = -(B z x))
    (f : E d → E (2 * d + q)) (hf : Continuous f) (hinj : Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  obtain ⟨h, embedded, valid⟩ := exists_parameterSphere hd
  obtain ⟨u, hu⟩ := hopf bits (antipodalTest f B h) (continuous_antipodalTest hf hB embedded.continuous)
    (fun x y => antipodalTest_from_neg x y) (fun x y => antipodalTest_aux_neg x (ho y))
  exact geometry_of_test_zero hinj hi h0 embedded.injective valid hu

/-- Three-factor test, at the exact target dimension of Theorem 3. -/
theorem trapezoid_of_bioddFamily {d p q : ℕ} (hd : 0 < d)
    (hmp : DisjointBits (2 * d) p) (hmq : DisjointBits (2 * d) q) (hpq : DisjointBits p q)
    (B : (Sphere p × Sphere q) → E d → E d) (hB : Continuous (uncurry B))
    (hi : ∀ z, Injective (B z)) (h0 : ∀ z, B z 0 = 0)
    (ho₁ : ∀ u v x, B (-u, v) x = -(B (u, v) x)) (ho₂ : ∀ u v x, B (u, -v) x = -(B (u, v) x))
    (f : E d → E (2 * d + p + q)) (hf : Continuous f) (hinj : Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  obtain ⟨h, embedded, valid⟩ := exists_parameterSphere hd
  obtain ⟨u, hu⟩ := hopf3 hmp hmq hpq (antipodalTest f B h) (continuous_antipodalTest hf hB embedded.continuous)
    (fun x y z => antipodalTest_from_neg x (y, z))
    (fun x y z => antipodalTest_aux_neg x (ho₁ y z))
    (fun x y z => antipodalTest_aux_neg x (ho₂ y z))
  exact geometry_of_test_zero hinj hi h0 embedded.injective valid hu

end Trapezoid

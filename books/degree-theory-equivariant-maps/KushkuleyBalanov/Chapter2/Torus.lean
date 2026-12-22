module

public import KushkuleyBalanov.Chapter2.Reflection
public import TopComb.Index.EquivHopf.CircleDegree
import TopComb.TransformationGroups.LargeFiniteSubgroups
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Chapter 2. Equivariant self-maps of a torus

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Example 2.3, pp. 40–41. Coordinate rotations of relatively prime orders define a free
cyclic action on the two-torus. The degrees of equivariant power maps on this torus
need not be congruent modulo the order of the acting group.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb.EquivHopf

namespace KushkuleyBalanov

local notation "T²" => Circle × Circle
local notation "L" => EuclideanSpace ℝ (Fin 1)

local instance : ChartedSpace (L × L) T² := prodChartedSpace L Circle L Circle

/-- The two coordinate power maps in Example 2.3. -/
def torusPower (a b : ℤ) : C(T², T²) :=
  ContinuousMap.prodMap ⟨fun x => x ^ a, continuous_zpow a⟩
    ⟨fun y => y ^ b, continuous_zpow b⟩

private theorem exists_rotations {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    ∃ α : Multiplicative (ZMod (p * q)) →* T², Function.Injective α ∧
      ∀ g, (α g).1 ^ p = 1 ∧ (α g).2 ^ q = 1 := by
  obtain ⟨u, hu⟩ := TopComb.exists_orderOf_circle_eq hp
  obtain ⟨v, hv⟩ := TopComb.exists_orderOf_circle_eq hq
  let H := Subgroup.zpowers (u, v)
  have hH : Nat.card H = p * q := by rw [Nat.card_zpowers, Prod.orderOf_mk, hu, hv, hc.lcm_eq_mul]
  let e : Multiplicative (ZMod (p * q)) ≃* H := hH ▸ zmodCyclicMulEquiv (G := H) inferInstance
  refine ⟨H.subtype.comp e.toMonoidHom, fun _ _ h => e.injective (Subtype.ext h), fun g => ?_⟩
  change (e g).val.1 ^ p = 1 ∧ (e g).val.2 ^ q = 1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (e g).property
  rw [← hk]
  have hpow (x : Circle) : (x ^ k) ^ orderOf x = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hfst : ((u, v) ^ k).1 = u ^ k := map_zpow (MonoidHom.fst Circle Circle) (u, v) k
  have hsnd : ((u, v) ^ k).2 = v ^ k := map_zpow (MonoidHom.snd Circle Circle) (u, v) k
  rw [hfst, hsnd, ← hu, ← hv]
  exact ⟨hpow u, hpow v⟩

private theorem rotation_power {u : Circle} {p : ℕ} (h : u ^ p = 1) (a : ℤ) (x : Circle) :
    (u * x) ^ (a * p + 1) = u * x ^ (a * p + 1) := by
  rw [mul_zpow, zpow_add, zpow_mul', zpow_natCast, h, one_zpow, zpow_one, one_mul]

/-- One free cyclic action works for every pair of exponents in Example 2.3. -/
theorem torusPower_free_action {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    ∃ A : Multiplicative (ZMod (p * q)) →* (T² ≃ₜ T²),
      (∀ g x, A g x = x → g = 1) ∧
      ∀ (r z : ℤ) g x, torusPower (r * p + 1) (z * q + 1) (A g x) =
        A g (torusPower (r * p + 1) (z * q + 1) x) := by
  obtain ⟨α, hi, hα⟩ := exists_rotations hp hq hc
  let A : Multiplicative (ZMod (p * q)) →* (T² ≃ₜ T²) :=
    { toFun g := Homeomorph.mulLeft (α g)
      map_one' := by ext x : 1; change α 1 * x = x; rw [map_one, one_mul]
      map_mul' := fun g h => by
        ext x : 1
        change α (g * h) * x = α g * (α h * x)
        rw [map_mul, mul_assoc] }
  refine ⟨A, fun g x h => hi ?_, fun r z g x => ?_⟩
  · exact mul_right_cancel (show α g * x = α 1 * x by rw [map_one, one_mul]; exact h)
  · exact Prod.ext (rotation_power (hα g).1 r x.1) (rotation_power (hα g).2 z x.2)

/-- The precise criterion for agreement with the identity degree. -/
theorem torusPower_congruence_iff {p q : ℕ} (hc : p.Coprime q) (r z : ℤ) :
    1 ≡ (r * p + 1) * (z * q + 1) [ZMOD (p * q : ℕ)] ↔ (p : ℤ) ∣ z ∧ (q : ℤ) ∣ r := by
  rw [Int.modEq_iff_dvd, Nat.cast_mul]
  have h := hc.isCoprime
  constructor
  · intro hd
    constructor
    · apply h.dvd_of_dvd_mul_right
      have hd' := (dvd_mul_right (p : ℤ) (q : ℤ)).trans hd
      have he : (r * p + 1) * (z * q + 1) - 1 = z * q + p * (r * (z * q + 1)) := by ring
      rw [he] at hd'
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd'
    · apply h.symm.dvd_of_dvd_mul_right
      have hd' := (dvd_mul_left (q : ℤ) (p : ℤ)).trans hd
      have he : (r * p + 1) * (z * q + 1) - 1 = r * p + q * (z * (r * p + 1)) := by ring
      rw [he] at hd'
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd'
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a * b * p * q + a + b, by ring⟩

/-- The degree of a coordinatewise power map of the torus is the product of the
two exponents, with either choice of orientation of the circle. -/
theorem degree_torusPower (o : HomologicalOrientation Circle L 1) (a b : ℤ) :
    let t := prodOrientation finrank_euclideanSpace_fin finrank_euclideanSpace_fin o o
    t.degree t (by simp) (torusPower a b) = a * b := by
  dsimp only [torusPower]
  rw [degree_prodMap, degree_circle_zpow, degree_circle_zpow]

/-- **Example 2.3**. For coprime positive orders, one free action of the cyclic group
of order `p * q` makes all the indicated maps equivariant. The formula computes their
degrees and the precise criterion for congruence with the identity. -/
theorem example_2_3 (o : HomologicalOrientation Circle L 1)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    let t := prodOrientation finrank_euclideanSpace_fin finrank_euclideanSpace_fin o o
    ∃ A : Multiplicative (ZMod (p * q)) →* (T² ≃ₜ T²),
      (∀ g x, A g x = x → g = 1) ∧
      ∀ r z : ℤ, let f := torusPower (r * p + 1) (z * q + 1)
        (∀ g x, f (A g x) = A g (f x)) ∧
        t.degree t (by simp) f = (r * p + 1) * (z * q + 1) ∧
        (1 ≡ t.degree t (by simp) f [ZMOD (p * q : ℕ)] ↔ (p : ℤ) ∣ z ∧ (q : ℤ) ∣ r) := by
  obtain ⟨A, hfree, he⟩ := torusPower_free_action hp hq hc
  refine ⟨A, hfree, fun r z => ⟨he r z, degree_torusPower o _ _, ?_⟩⟩
  rw [degree_torusPower o]
  exact torusPower_congruence_iff hc r z

/-- **Example 2.3**, failure of the comparison principle with torus target.
Take `r = z = 1` and compare with the identity. -/
theorem example_2_3_not_congruent {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ (t : HomologicalOrientation T² (L × L) 2)
      (A : Multiplicative (ZMod (p * q)) →* (T² ≃ₜ T²)) (f : C(T², T²)),
      (∀ g x, A g x = x → g = 1) ∧ (∀ g x, f (A g x) = A g (f x)) ∧
      ¬ t.degree t (by simp) (ContinuousMap.id T²) ≡ t.degree t (by simp) f [ZMOD (p * q : ℕ)] := by
  obtain ⟨o⟩ := nonempty_circle_orientation
  obtain ⟨A, hfree, h⟩ := example_2_3 o (by omega : 0 < p) (by omega : 0 < q) hc
  obtain ⟨he, -, hd⟩ := h 1 1
  refine ⟨prodOrientation finrank_euclideanSpace_fin finrank_euclideanSpace_fin o o,
    A, _, hfree, he, ?_⟩
  rw [HomologicalOrientation.degree_id]
  intro hcong
  have hpd : (p : ℤ) ∣ 1 := (hd.mp hcong).1
  have : p ∣ 1 := by exact_mod_cast hpd
  exact hp.ne' (Nat.eq_one_of_dvd_one this)

end KushkuleyBalanov

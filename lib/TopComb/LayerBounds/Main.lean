module

public import TopComb.LayerBounds.Completion
public import TopComb.LayerBounds.Cover
public import TopComb.LayerBounds.Blocks

/-! # Diameter of a q-normal complex -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

variable {C : ℕ}

theorem cover_linear (h : Pure S d W) (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 1 ≤ q) (hqd : q < d) (hd : Deficiency S p) :
    let H := min (p - q) (d - q - 2)
    let b := (d - 1).choose (q - 1)
    b * (facetPathGraph S d).dist A B ≤
      3 * 2 ^ H * ((level S W q).card - d.choose q) := by
  intro H b
  have cost : ∀ f, Lipschitz S d f → StarCost S d W q (2 ^ H) 1 f := by
    intro f hf T ht X hx Y hy hle
    have hg := hd.link_good T d
    rw [ht] at hg
    have hg' : Good (familyLink (faces S) T) (d - T.card) H := by rw [ht]; exact hg
    have hl := local_linear h hn ht.ge (by omega) hg' hf hx hy
    omega
  have he := cover_bound h hn hc ha hb hq hqd.le (Nat.one_le_two_pow) cost
  change b * (_ + 1) + 3 * (2 ^ H * _) ≤ 3 * (2 ^ H * _) + 1 * b at he
  rw [Nat.mul_succ, Nat.one_mul] at he
  rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem cover_binomial {e : ℕ} (h : Pure S d W) (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 1 ≤ q) (hqd : q < d)
    (hp : e ≤ q + p) (base : ∀ f, LinearBase (layers S f) d e) :
    let b := (d - 1).choose (q - 1)
    let L := factor (W.card - d + 1) p
    b * ((facetPathGraph S d).dist A B + 1) ≤
      3 * L * ((level S W q).card - d.choose q) + L * b ∧
    b * (facetPathGraph S d).dist A B <
      3 * L * ((level S W q).card - d.choose q + b) := by
  intro b L
  have cost : ∀ f, Lipschitz S d f → StarCost S d W q L L f := by
    intro f hf T ht X hx Y hy hle
    rw [← Nat.mul_succ]
    exact local_pascal h hn ht.ge (by omega : e ≤ T.card + p) hf (base f) hx hy hle
  have he := cover_bound h hn hc ha hb hq hqd.le le_rfl cost
  change b * (_ + 1) + 3 * (L * _) ≤ 3 * (L * _) + L * b at he
  have hb' : 0 < b := Nat.choose_pos (by omega)
  have h₁ : b * ((facetPathGraph S d).dist A B + 1) ≤
      3 * L * ((level S W q).card - d.choose q) + L * b := by
    rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
    omega
  refine ⟨h₁, ?_⟩
  rw [Nat.mul_add, Nat.mul_assoc 3 L b]
  rw [Nat.mul_succ] at h₁
  omega

/-- Main Theorem D, both estimates with the positive denominator of μ cleared. -/
theorem main_theorem_D (h : Pure S d W) (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 1 ≤ q) (hqd : q < d) (hd : Deficiency S p) :
    let H := min (p - q) (d - q - 2)
    let b := (d - 1).choose (q - 1)
    let t := (level S W q).card - d.choose q
    b * (facetPathGraph S d).dist A B ≤ 3 * 2 ^ H * t ∧
    b * (facetPathGraph S d).dist A B < 3 * factor (W.card - d + 1) (d - q - 1) * (t + b) :=
  ⟨cover_linear h hn hc ha hb hq hqd hd,
    (cover_binomial (p := d - q - 1) h hn hc ha hb hq hqd
      (by omega : d - 1 ≤ q + (d - q - 1)) (fun f => linear_rank_one _ _)).2⟩

/-- Main Theorem E(b), conditional on Conjecture 7.1. -/
theorem main_theorem_Eb (conj : Conjecture71 ι) (h : Pure S d W)
    (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 1 ≤ q) (hqd : q < d) (hd : Deficiency S p) :
    let b := (d - 1).choose (q - 1)
    b * (facetPathGraph S d).dist A B <
      3 * factor (W.card - d + 1) (p - q) * ((level S W q).card - d.choose q + b) :=
  (cover_binomial (p := p - q) h hn hc ha hb hq hqd (by omega : p ≤ q + (p - q))
    (fun f => LayerDeficiency.base (hd.layered h f) conj)).2

end TopComb.LayerBounds

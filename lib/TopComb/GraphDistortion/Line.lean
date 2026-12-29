module

public import TopComb.GraphDistortion.Charge

/-! # Trivializing short-pair charges on arbitrary subsets of an interval -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X : Type*} [MetricSpace X] {U : Set X} {A : Charge X} {r L : ℝ}

private theorem line_step {D : Set ℝ} {B : Charge ℝ}
    (hr : 0 < r) (h : Cocycle D (4*r) B) (n : ℕ) :
    ∃ b : ℝ → ZMod 2, ∀ x ∈ D, ∀ y ∈ D, x ∈ Icc 0 (n*r) → y ∈ Icc 0 (n*r) →
      dist x y ≤ r → B x y = b x - b y := by
  induction n with
  | zero =>
    refine ⟨0,fun x hx y _ hx' hy' _ => ?_⟩
    simp only [Nat.cast_zero,zero_mul,Set.mem_Icc] at hx' hy'
    have ey : y = x := by linarith
    subst y
    have he : dist x x < 4*r := by rw [dist_self]; positivity
    have he' := h x hx x hx x hx he he he
    simpa using he'
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    let m := n*r
    let T := D ∩ Icc (m-r) (m+r)
    have ex : ∃ c : ℝ → ZMod 2, (∀ x ∈ T, ∀ y ∈ T, B x y = c x - c y) ∧
        ∀ x ∈ T, x ∈ Icc 0 m → c x = b x := by
      have bd : ∀ x ∈ T, ∀ y ∈ T, dist x y < 4*r := by
        rintro x ⟨_,hx,hx'⟩ y ⟨_,hy,hy'⟩
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith
      have aux (q) (hq : q ∈ T) :
          ∀ x ∈ T, ∀ y ∈ T, B x y = (B x q + b q) - (B y q + b q) := by
        intro x hx y hy
        rw [add_sub_add_right_eq_sub,eq_sub_iff_add_eq]
        exact h x hx.1 y hy.1 q hq.1 (bd x hx y hy) (bd y hy q hq) (bd x hx q hq)
      by_cases ho : (T ∩ Icc 0 m).Nonempty
      · obtain ⟨q,hq,hq'⟩ := ho
        refine ⟨_,aux q hq,fun x hx hx' => ?_⟩
        rw [hb x hx.1 q hq.1 hx' hq',sub_add_cancel]
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [hx.2.1,hq.2.1,hx'.2,hq'.2]
      by_cases ht : T.Nonempty
      · obtain ⟨q,hq⟩ := ht
        exact ⟨_,aux q hq,fun x hx hx' => (ho ⟨x,hx,hx'⟩).elim⟩
      exact ⟨0,fun x hx => (ht ⟨x,hx⟩).elim,fun x hx => (ht ⟨x,hx⟩).elim⟩
    obtain ⟨c,hc,he⟩ := ex
    let b' := fun x => if x ≤ m then b x else c x
    have eh (x) (hx : x ∈ T) (hx' : 0 ≤ x) : b' x = c x := by
      unfold b'
      split
      · exact (he x hx ⟨hx',by assumption⟩).symm
      · rfl
    refine ⟨b',fun x hx y hy hx' hy' hd => ?_⟩
    rw [Nat.cast_succ,add_mul,one_mul] at hx' hy'
    change x ∈ Icc 0 (m+r) at hx'
    change y ∈ Icc 0 (m+r) at hy'
    by_cases ho : x ≤ m ∧ y ≤ m
    · simpa [b',ho.1,ho.2] using hb x hx y hy ⟨hx'.1,ho.1⟩ ⟨hy'.1,ho.2⟩ hd
    rw [Real.dist_eq,abs_le] at hd
    have tx : x ∈ T := ⟨hx,by by_contra! hn; exact ho ⟨by linarith,by linarith⟩,hx'.2⟩
    have ty : y ∈ T := ⟨hy,by by_contra! hn; exact ho ⟨by linarith,by linarith⟩,hy'.2⟩
    rw [eh x tx hx'.1,eh y ty hy'.1,hc x tx y ty]

/-- Primitive along an edge. Only points in U impose constraints. -/
theorem primitive (h : Cocycle U r A) (hr : 0 < r) (p : ℝ → X)
    (hp : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (p s) (p t) ≤ dist s t) :
    ∃ b : ℝ → ZMod 2, b 0 = 0 ∧ ∀ s ∈ Icc 0 L, p s ∈ U →
      ∀ t ∈ Icc 0 L, p t ∈ U → dist s t ≤ r/4 → A (p s) (p t) = b s - b t := by
  let D := Icc 0 L ∩ p ⁻¹' U
  have he : Cocycle D (4*(r/4)) (fun x y => A (p x) (p y)) := by
    rw [show 4*(r/4) = r by ring]
    intro x hx y hy z hz hxy hyz hxz
    exact h _ hx.2 _ hy.2 _ hz.2 ((hp _ hx.1 _ hy.1).trans_lt hxy)
      ((hp _ hy.1 _ hz.1).trans_lt hyz) ((hp _ hx.1 _ hz.1).trans_lt hxz)
  obtain ⟨n,hn⟩ := exists_nat_gt (L / (r/4))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨b,hb⟩ := line_step (by positivity) he n
  refine ⟨fun x => b x - b 0,sub_self _,fun s hs hs' t ht ht' hd => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hb s ⟨hs,hs'⟩ t ⟨ht,ht'⟩ ⟨hs.1,hs.2.trans hn.le⟩ ⟨ht.1,ht.2.trans hn.le⟩ hd

end TopComb.GraphDistortion

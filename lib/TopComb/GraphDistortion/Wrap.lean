module

public import TopComb.GraphDistortion.Attach

/-! # Parity on a circle coordinate of an edge -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X : Type*} [MetricSpace X] {U : Set X} {r L t : ℝ} {x y : X}

/-- A nonexpanding parameter with its two ends identified. -/
structure Winding (X : Type*) [MetricSpace X] where
  /-- Circumference of the target circle. -/
  len : ℝ
  pos : 0 < len
  /-- The coordinate in the half-open interval starting at zero. -/
  atPt : X → ℝ
  bounds : ∀ x, atPt x ∈ Ico 0 len
  short : ∀ x y, min |atPt x - atPt y| (len - |atPt x - atPt y|) ≤ dist x y

namespace Winding

variable (w : Winding X)

/-- Charge of a short pair, equal to one for a crossing of the seam. -/
noncomputable def wrap : Charge X := fun x y =>
  if w.len/2 < |w.atPt x - w.atPt y| then 1 else 0

private theorem one_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem either (h : dist x y < w.len/3) :
    (w.wrap x y = 0 ∧ |w.atPt x - w.atPt y| < w.len/3) ∨
    (w.wrap x y = 1 ∧ 2*w.len/3 < |w.atPt x - w.atPt y|) := by
  rcases min_lt_iff.mp ((w.short x y).trans_lt h) with hh | hh
  · exact .inl ⟨ite_eq_right (by linarith [w.pos]),hh⟩
  · exact .inr ⟨ite_eq_left (by linarith [w.pos]),by linarith⟩

private theorem three {a b c : ℝ} (ha : a ∈ Ico 0 L) (hb : b ∈ Ico 0 L) (hc : c ∈ Ico 0 L)
    (h₁ : 2*L/3 < |a-b|) (h₂ : 2*L/3 < |b-c|) (h₃ : 2*L/3 < |a-c|) : False := by
  rcases lt_abs.mp h₁ with h₁|h₁ <;> rcases lt_abs.mp h₂ with h₂|h₂ <;>
    rcases lt_abs.mp h₃ with h₃|h₃ <;> linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem cocycle (hr : r ≤ w.len/3) : Cocycle U r w.wrap := by
  intro a _ b _ c _ h₁ h₂ h₃
  rcases w.either (h₁.trans_le hr) with ⟨u,hu⟩|⟨u,hu⟩ <;>
    rcases w.either (h₂.trans_le hr) with ⟨v,hv⟩|⟨v,hv⟩ <;>
    rcases w.either (h₃.trans_le hr) with ⟨z,hz⟩|⟨z,hz⟩ <;>
    simp only [u,v,z,zero_add,add_zero,one_one] <;> exfalso
  · linarith [abs_sub_le (w.atPt a) (w.atPt b) (w.atPt c)]
  · have h := abs_sub_le (w.atPt b) (w.atPt a) (w.atPt c)
    rw [abs_sub_comm (w.atPt b) (w.atPt a)] at h
    linarith
  · have h := abs_sub_le (w.atPt a) (w.atPt c) (w.atPt b)
    rw [abs_sub_comm (w.atPt c) (w.atPt b)] at h
    linarith
  · exact three (w.bounds a) (w.bounds b) (w.bounds c) hu hv hz

/-- Cutting the coordinate at t trivializes its charge off that fiber. -/
noncomputable def mark (t : ℝ) (x : X) : ZMod 2 := if t < w.atPt x then 1 else 0

private theorem marked {a b ε : ℝ} (ha : a ∈ Ico 0 L) (hb : b ∈ Ico 0 L)
    (hε : ε ≤ L/2) (he : ε ≤ t) (hf : ε ≤ L-t)
    (hg : ε ≤ |a-t|) (hd : min |a-b| (L-|a-b|) < ε) :
    (if L/2 < |a-b| then (1 : ZMod 2) else 0) =
      (if t < a then 1 else 0) - (if t < b then 1 else 0) := by
  rcases min_lt_iff.mp hd with hd|hd
  · rw [ite_eq_right (not_lt.mpr (hd.le.trans hε))]
    have iff : t < a ↔ t < b := by
      obtain ⟨u,v⟩ := abs_lt.mp hd
      rcases le_abs.mp hg with h|h <;> constructor <;> intro <;> linarith
    simp only [iff,sub_self]
  · rw [ite_eq_left (by linarith : L/2 < |a-b|)]
    rcases lt_abs.mp (show L-ε < |a-b| by linarith) with h|h
    · rw [ite_eq_left (by linarith [hb.1] : t < a),
        ite_eq_right (by linarith [ha.2] : ¬ t < b),sub_zero]
    · rw [ite_eq_right (by linarith [hb.2] : ¬ t < a),ite_eq_left (by linarith [ha.1] : t < b),
        zero_sub,ZMod.neg_eq_self_mod_two]

theorem marked_near (ht : t ∈ Ioo 0 w.len) (hx : w.atPt x ≠ t) :
    ∀ᶠ y in 𝓝 x, w.wrap x y = w.mark t x - w.mark t y := by
  let ε := min (min (w.len/2) t) (min (w.len-t) |w.atPt x-t|)
  have hp := w.pos
  have he : 0 < ε := lt_min (lt_min (by positivity) ht.1)
    (lt_min (sub_pos.mpr ht.2) (abs_pos.mpr (sub_ne_zero.mpr hx)))
  refine Metric.eventually_nhds_iff.mpr ⟨ε,he,fun y hy => ?_⟩
  rw [dist_comm] at hy
  exact marked (w.bounds x) (w.bounds y)
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    ((w.short x y).trans_lt hy)

end Winding

end TopComb.GraphDistortion

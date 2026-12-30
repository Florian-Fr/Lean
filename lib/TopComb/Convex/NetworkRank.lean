module

public import TopComb.Convex.Network
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Rank of a system of tight differences
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {i j : E}

def values (G : Network V E) (F : Finset E) (o : V) : (V → ℝ) →ₗ[ℝ] (Option F → ℝ) where
  toFun p a := a.elim (p o) fun e => G.grad p e.val
  map_add' p r := by
    ext a
    cases a <;> simp [grad]; ring
  map_smul' c p := by
    ext a
    cases a <;> simp [grad, mul_sub]

theorem Simple.surj (hs : G.Simple h) (hf : G.Valid h F) (o : V) :
    Function.Surjective (G.values F o) := by
  intro y
  obtain ⟨p,hp⟩ := hs F hf (fun e => if he : e ∈ F then -y (some ⟨e,he⟩) else 0)
  refine ⟨fun a => p a + (y none - p o), ?_⟩
  ext a
  rcases a with _|⟨e,he⟩
  · change p o + _ = _
    ring
  · specialize hp e he
    simp only [dite_eq_left he] at hp
    change (p (G.dst e) + (y none - p o)) - (p (G.src e) + (y none - p o)) = y (some ⟨e,he⟩)
    unfold grad at hp
    linarith

variable [Fintype V]

theorem Simple.size (hs : G.Simple h) (hf : G.Valid h F) (o : V) :
    F.card + 1 ≤ Fintype.card V := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (hs.surj hf o)

theorem Simple.flat (hs : G.Simple h) (hf : G.Valid h F)
    (hc : F.card+1 = Fintype.card V) : G.Flat F := by
  intro p hp e
  have hi : Function.Injective (G.values F (G.src e)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa using hc.symm)).mpr (hs.surj hf _)
  have eq : p = fun _ => p (G.src e) := by
    apply hi
    ext a
    rcases a with _|⟨i,hi⟩
    · rfl
    · change G.grad p i = p _ - p _
      rw [hp i hi, sub_self]
  exact sub_eq_zero.mpr (congrFun eq (G.dst e))

theorem exists_free (G : Network V E) (F : Finset E) (hF : F.card + 2 ≤ Fintype.card V) :
    ∃ p, G.Free F p ∧ ∃ a b, p a ≠ p b := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hh : ¬ Function.Injective (G.values F o) := by
    intro hi
    have hle : F.card + 1 ≤ F.card := by
      have : Fintype.card V ≤ F.card + 1 := by
        simpa using LinearMap.finrank_le_finrank_of_injective hi
      omega
    omega
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨p,q,hpq,hne⟩ := hh
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  refine ⟨p - q, fun i hi => ?_, a, o, ?_⟩
  · have h : G.grad p i = G.grad q i := congrFun hpq (some ⟨i,hi⟩)
    simp only [grad, Pi.sub_apply] at h ⊢
    linarith
  · have h : p o = q o := congrFun hpq none
    simpa only [Pi.sub_apply, h, sub_self, ne_eq, sub_eq_zero] using ha

end TopComb.Network

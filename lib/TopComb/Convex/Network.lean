module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith

/-!
# Difference constraints on a network

A potential at the vertices changes the slack of each inequality by a
difference. Faces are specified by the inequalities required to be tight.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TopComb

structure Network (V E : Type*) where
  src : E → V
  dst : E → V

namespace Network

variable {V E : Type*} (G : Network V E)

def grad (p : V → ℝ) (e : E) : ℝ := p (G.dst e) - p (G.src e)

def Valid (h : E → ℝ) (F : Finset E) : Prop :=
  ∃ p : V → ℝ, (∀ e, 0 ≤ h e + G.grad p e) ∧ ∀ e ∈ F, h e + G.grad p e = 0

def Free (F : Finset E) (p : V → ℝ) : Prop := ∀ e ∈ F, G.grad p e = 0

def Flat (F : Finset E) : Prop := ∀ p, G.Free F p → ∀ e, G.grad p e = 0

def Bounded : Prop := ∀ p, (∀ e, 0 ≤ G.grad p e) → ∀ a b, p a = p b

def Simple (h : E → ℝ) : Prop :=
  ∀ F, G.Valid h F → ∀ x : E → ℝ, ∃ p, ∀ e ∈ F, x e + G.grad p e = 0

def Strict (h : E → ℝ) (F : Finset E) : Prop :=
  ∃ p : V → ℝ, (∀ e ∉ F, 0 < h e + G.grad p e) ∧ ∀ e ∈ F, h e + G.grad p e = 0

def Refines (h a : E → ℝ) : Prop := ∀ F, G.Valid h F → G.Valid a F

def link [Fintype E] (h : E → ℝ) (F : Finset E) : Finset E :=
  univ.filter fun e => e ∉ F ∧ G.Valid h (insert e F)

@[simp] theorem mem_link [Fintype E] {h : E → ℝ} {F : Finset E} {e : E} :
    e ∈ G.link h F ↔ e ∉ F ∧ G.Valid h (insert e F) := mem_filter_univ _

theorem Valid.subset {G : Network V E} {h : E → ℝ} {F D : Finset E}
    (hF : G.Valid h F) (hd : D ⊆ F) : G.Valid h D := by
  obtain ⟨p,hp,he⟩ := hF
  exact ⟨p,hp,fun i hi => he i (hd hi)⟩

end Network
end TopComb

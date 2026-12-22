module

public import KushkuleyBalanov.Chapter3.Semifree

/-!
# Chapter 3, §3.1. Successive free normal spheres

Let G → Q be a surjection with nontrivial kernel H. Adjoin a free G-sphere
to an orthogonal Q-sphere by taking their join. Equivariant maps restrict
to Q-maps on the H-fixed face. The degree on the whole sphere is the
degree on that face times the normal coefficient, up to a multiple of |G|.

Applying this to a semifree Q-sphere gives the three rows of the fixed-set
degree comparison at 1, H and G, a case of Theorem 3.1. The coefficients for
the two adjacent inclusions multiply to give the coefficient across the entire
chain.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb TopComb.Examples TopComb.EquivHopf

namespace KushkuleyBalanov

variable {a b c : ℕ} {G Q : Type*} [Group G] [Finite G] [Group Q]
  (π : G →* Q) (hsurj : Function.Surjective π) (hker : ∃ k ≠ (1 : G), π k = 1)

local notation "R" n => (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
local notation "O" n => HomologicalOrientation (Sphere n) (EuclideanSpace ℝ (Fin n)) n

variable (ν : G →* R c) (hv : ∀ k v, ‖ν k v‖ = ‖v‖)
  (ν' : G →* R c) (hv' : ∀ k v, ‖ν' k v‖ = ‖v‖)
  (hν : ∀ k x, sphereActionHom ν hv k x = x → k = 1)
  (hν' : ∀ k x, sphereActionHom ν' hv' k x = x → k = 1)
  (hc : 0 < c) (r : O c) (z : Sphere c)

include hsurj hker hν hν' hc r

section Quotient

variable (σ : Q →* R b) (hs : ∀ k v, ‖σ k v‖ = ‖v‖)
  (σ' : Q →* R b) (hs' : ∀ k v, ‖σ' k v‖ = ‖v‖)
  (hb : 0 < b) (p : O b) (s : O (b + c + 1))

local notation "J" => sphereActionHom (joinRepresentation (σ.comp π) ν)
  (norm_joinRepresentation (σ.comp π) ν (fun k => hs (π k)) hv)
local notation "J'" => sphereActionHom (joinRepresentation (σ'.comp π) ν')
  (norm_joinRepresentation (σ'.comp π) ν' (fun k => hs' (π k)) hv')

include hb in
/-- A single step of the degree recursion for a quotient action.
The coefficient is independent of the two maps. -/
theorem degree_difference_free_block :
    ∃ α : ℤ, IsCoprime α (Nat.card G : ℤ) ∧
      ∀ φ ψ : C(Sphere (b + c + 1), Sphere (b + c + 1)),
        (∀ k x, φ (J k x) = J' k (φ x)) → (∀ k x, ψ (J k x) = J' k (ψ x)) →
        ∃ (f g : C(Sphere b, Sphere b)) (l : ℤ),
          (∀ x, φ (joinFace b z x) = joinFace b z (f x)) ∧
          (∀ x, ψ (joinFace b z x) = joinFace b z (g x)) ∧
          (∀ k x, f (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (f x)) ∧
          (∀ k x, g (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (g x)) ∧
          s.degree s finrank_euclideanSpace_fin φ - s.degree s finrank_euclideanSpace_fin ψ =
            l * (Nat.card G : ℤ) + α *
              (p.degree p finrank_euclideanSpace_fin f -
                p.degree p finrank_euclideanSpace_fin g) := by
  obtain ⟨k, hk, he⟩ := hker
  have hfix (x : Sphere b) : sphereActionHom (σ.comp π) (fun l => hs (π l)) k x = x := by
    change sphereActionHom σ hs (π k) x = x
    rw [he, map_one]
    rfl
  obtain ⟨u, -, hu, h⟩ := corollary_3_1_free_block ν hv ν' hv' hν hν' hc r
    (σ.comp π) (fun l => hs (π l)) (σ'.comp π) (fun l => hs' (π l))
    ⟨k, hk, hfix⟩ hb p s z
  refine ⟨_, hu, ?_⟩
  intro φ ψ hφ hψ
  obtain ⟨f, hf, hf', i, hi⟩ := h φ hφ
  obtain ⟨g, hg, hg', j, hj⟩ := h ψ hψ
  refine ⟨f, g, i - j, hf, hg, ?_, ?_, ?_⟩
  · intro t x
    obtain ⟨l, rfl⟩ := hsurj t
    exact hf' l x
  · intro t x
    obtain ⟨l, rfl⟩ := hsurj t
    exact hg' l x
  rw [hi, hj]
  ring

end Quotient

variable [Finite Q] [Nontrivial Q]
  (τ : Q →* R a) (ht : ∀ k v, ‖τ k v‖ = ‖v‖)
  (τ' : Q →* R a) (ht' : ∀ k v, ‖τ' k v‖ = ‖v‖)
  (σ : Q →* R b) (hs : ∀ k v, ‖σ k v‖ = ‖v‖)
  (σ' : Q →* R b) (hs' : ∀ k v, ‖σ' k v‖ = ‖v‖)
  (hσ : ∀ k x, sphereActionHom σ hs k x = x → k = 1)
  (hσ' : ∀ k x, sphereActionHom σ' hs' k x = x → k = 1)
  (hfix : ∀ k x, sphereActionHom τ ht k x = x)
  (ha : 0 < a) (hb : 0 < b) (o : O a) (p : O b) (q : O (a + b + 1))
  (s : O (a + b + 1 + c + 1)) (y : Sphere b)

local notation "B" => MonoidHom.comp (joinRepresentation τ σ) π
local notation "B'" => MonoidHom.comp (joinRepresentation τ' σ') π
local notation "J" => sphereActionHom (joinRepresentation B ν) (norm_joinRepresentation B ν
  (fun k => norm_joinRepresentation τ σ ht hs (π k)) hv)
local notation "J'" => sphereActionHom (joinRepresentation B' ν') (norm_joinRepresentation B' ν'
  (fun k => norm_joinRepresentation τ' σ' ht' hs' (π k)) hv')

include hσ hσ' hfix ha hb p

/-- A case of Theorem 3.1: the chain 1 < ker π < G on an iterated join of
orthogonal spheres with free normal factors.
Both normal coefficients are chosen before the maps. In the expanded
formula the coefficient for the outermost inclusion is their product,
as in Corollaries 3.9 and 3.10. -/
theorem theorem_3_1_three_types :
    ∃ α β : ℤ, IsCoprime α (Nat.card G : ℤ) ∧ IsCoprime β (Nat.card Q : ℤ) ∧
      ∀ φ ψ : C(Sphere (a + b + 1 + c + 1), Sphere (a + b + 1 + c + 1)),
        (∀ k x, φ (J k x) = J' k (φ x)) → (∀ k x, ψ (J k x) = J' k (ψ x)) →
        ∃ (f g : C(Sphere (a + b + 1), Sphere (a + b + 1)))
          (u v : C(Sphere a, Sphere a)) (l m n : ℤ),
          (∀ x, φ (joinFace (a + b + 1) z x) = joinFace (a + b + 1) z (f x)) ∧
          (∀ x, ψ (joinFace (a + b + 1) z x) = joinFace (a + b + 1) z (g x)) ∧
          (∀ x, f (joinFace a y x) = joinFace a y (u x)) ∧
          (∀ x, g (joinFace a y x) = joinFace a y (v x)) ∧
          o.degree o finrank_euclideanSpace_fin u - o.degree o finrank_euclideanSpace_fin v = n ∧
          q.degree q finrank_euclideanSpace_fin f - q.degree q finrank_euclideanSpace_fin g =
            m * (Nat.card Q : ℤ) + β * n ∧
          s.degree s finrank_euclideanSpace_fin φ - s.degree s finrank_euclideanSpace_fin ψ =
            l * (Nat.card G : ℤ) + α * m * (Nat.card Q : ℤ) + (α * β) * n := by
  obtain ⟨α, hα, h⟩ := degree_difference_free_block π hsurj hker ν hv ν' hv' hν hν' hc r z
    (joinRepresentation τ σ) (norm_joinRepresentation τ σ ht hs)
    (joinRepresentation τ' σ') (norm_joinRepresentation τ' σ' ht' hs') (Nat.succ_pos _) q s
  obtain ⟨β, hβ, h'⟩ :=
    theorem_3_1_semifree σ hs σ' hs' hσ hσ' hb p τ ht τ' ht' ha o q y hfix
  refine ⟨α, β, hα, hβ, ?_⟩
  intro φ ψ hφ hψ
  obtain ⟨f, g, l, hf, hg, hf', hg', hl⟩ := h φ ψ hφ hψ
  obtain ⟨u, v, m, n, hu, hv, hn, hm⟩ := h' f g hf' hg'
  refine ⟨f, g, u, v, l, m, n, hf, hg, hu, hv, hn, hm, ?_⟩
  rw [hl, hm]
  ring

end KushkuleyBalanov

module

public import NeuralCodes.RabinBasis
public import NeuralCodes.CentralRel

/-!
# Abelian cochains of the central presentation

The relator coordinates split into the centrality relations and the gluing
relations. In an abelian target the former have value one, while the latter
determine the generator values uniquely.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I : Type} {k : ℕ}

/-- Evaluate each relator under an assignment of values to the generators. -/
def evaluate {G : Type} [CommGroup G] (r : Fin k ⊕ I → FreeGroup I)
    (v : I → G) (j : Fin k ⊕ I) : G :=
  FreeGroup.lift v (r j)

/-- The sequence from generator assignments to relator assignments and then
to the first `k` coordinates is exact, with injective first map. -/
def ExactCochains (r : Fin k ⊕ I → FreeGroup I) (G : Type) [CommGroup G] : Prop :=
  Function.Injective (evaluate (G := G) r) ∧
    ∀ y : Fin k ⊕ I → G, (∃ v, evaluate r v = y) ↔ ∀ j, y (.inl j) = 1

/-- Exactness for all abelian targets, independent of the choice of test word. -/
theorem exact_cochains {A : Type} {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}
    {r : Fin k ⊕ L A → FreeGroup (L A)}
    (he : ∀ j, r (.inl j) ∈ centralize (old S))
    (hg : ∀ i, r (.inr i) = joinRel d w i) (G : Type) [CommGroup G] :
    ExactCochains r G := by
  have hc (v : L A → G) (j : Fin k) : evaluate r v (.inl j) = 1 := by
    obtain ⟨u, -, i, hi⟩ := he j
    rw [evaluate, ← hi, centralRel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul,
      mul_comm]
  have hb := basis (G := G) d w
  constructor
  · intro v v' hv
    apply hb.1
    funext i
    simpa only [evaluate, hg] using congrFun hv (.inr i)
  intro y
  constructor
  · rintro ⟨v, rfl⟩
    exact hc v
  intro hy
  obtain ⟨v, hv⟩ := hb.2 (fun i => y (.inr i))
  refine ⟨v, ?_⟩
  funext j
  cases j with
  | inl j => exact (hc v j).trans (hy j).symm
  | inr i => simpa only [evaluate, hg] using congrFun hv i

end NeuralCodes.Rabin

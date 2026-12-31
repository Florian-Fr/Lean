import RandomThresholds.PruningGraphConnector

/-! Exact bijection of genuine oriented connector edges with developed
incidence labels, hence actual connectors occur uniquely over each edge
of the incidence tree. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

theorem chordWord_mul (g : GAGroup (J := J) V E F X a) (j : J) :
    (inverseWord V E F X a (g * (of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j))⁻¹)).prod =
    of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j) * (inverseWord V E F X a g).prod := by
  rw [inverseWord_prod,inverseWord_prod,mul_inv_rev,inv_inv]

noncomputable def connectorLabel : ActualConnector (J := J) V E F X a A → Bool →
    IncidenceLift (J := J) (blockGroup V E F X a) A
  | (g,.inl k), false => .base (inverseWord V E F X a g) k.1.1 k.1.2 k.2.1
  | (g,.inl k), true => .base (inverseWord V E F X a g) k.1.2 k.1.1 k.2.1.symm
  | (g,.inr j), false => .forward (inverseWord V E F X a g)
    (inverseWord V E F X a (g * (of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j))⁻¹)) j
      (chordWord_mul V E F X a g j)
  | (g,.inr j), true => .backward (inverseWord V E F X a g)
    (inverseWord V E F X a (g * (of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j))⁻¹)) j
      (chordWord_mul V E F X a g j)

theorem retrieve_connectorLabel (k : ActualConnector (J := J) V E F X a A) (b : Bool) :
    retrieveConnector V E F X a A (connectorLabel V E F X a A k b) = (k,b) := by
  rcases k with ⟨g,k⟩
  rcases k with k|j
  · cases b
    · simp only [connectorLabel,retrieveConnector,dite_eq_left k.2.2,
        inverseWord_prod,inv_inv]
    · simp only [connectorLabel,retrieveConnector,dite_eq_right (not_lt_of_gt k.2.2),
        inverseWord_prod,inv_inv]
  · cases b <;> simp only [connectorLabel,retrieveConnector,inverseWord_prod,inv_inv]

theorem retrieveDart_connectorLabel (k : ActualConnector (J := J) V E F X a A) (b : Bool) :
    retrieveDart V E F X a A (connectorLabel V E F X a A k b) =
      connectorDart V E F X a A k b := by
  unfold retrieveDart
  rw [retrieve_connectorLabel]

/-- Actual oriented connector coordinates are uniquely determined by
their projected incidence endpoints. -/
theorem graph_connector_unique (hA : A.IsTree)
    (k l : ActualConnector (J := J) V E F X a A) (b c : Bool)
    (hs : graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start
      (connectorDart V E F X a A k b)) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start
      (connectorDart V E F X a A l c)))
    (ht : graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish
      (connectorDart V E F X a A k b)) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish
      (connectorDart V E F X a A l c))) : k = l ∧ b = c := by
  let u := connectorLabel V E F X a A k b
  let v := connectorLabel V E F X a A l c
  have he := retrieve_endpoints V E F X a p A src dst P u
  have hf := retrieve_endpoints V E F X a p A src dst P v
  dsimp [u] at he
  dsimp [v] at hf
  rw [retrieveDart_connectorLabel] at he hf
  have huv : u = v := IncidenceLift.eq_of_endpoints src dst hA u v
    (he.1.symm.trans (hs.trans hf.1)) (he.2.symm.trans (ht.trans hf.2))
  have hk := congrArg (retrieveConnector V E F X a A) huv
  dsimp only [u,v] at hk
  rw [retrieve_connectorLabel,retrieve_connectorLabel] at hk
  exact Prod.mk.inj hk

#print axioms retrieve_connectorLabel
#print axioms graph_connector_unique

end RandomThresholds.Pruning

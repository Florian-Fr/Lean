import RandomThresholds.PruningGraphAssembly

/-! Actual lifted incidence graph of the graph-of-spaces assembly is the
previously constructed free-product incidence tree. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

abbrev GAGroup := BlockFreeProduct (J := J) V E F X a
abbrev GAVertex := GAGroup (J := J) V E F X a × Sigma V
abbrev GAEdge := GAGroup (J := J) V E F X a × AssemblyEdge E A (J := J)

noncomputable def graphComponent (b : GAVertex (J := J) V E F X a) :
    VertexCoset (J := J) (blockGroup V E F X a) :=
  blockComponent V E F X a b.2.1 b.1

/-- The actual map from lifted vertices to the coset incidence graph is
surjective, with each coset possessing a canonical vertex-space root lift. -/
theorem graphComponent_surj : Function.Surjective (graphComponent (J := J) V E F X a) := by
  intro c
  refine ⟨(c.2.1.prod⁻¹,⟨c.1,a c.1⟩),?_⟩
  change vertexCosetOf _ (inverseWord V E F X a c.2.1.prod⁻¹) c.1 = c
  have h : inverseWord V E F X a c.2.1.prod⁻¹ = c.2.1 := by
    apply (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))).symm.injective
    change (inverseWord V E F X a c.2.1.prod⁻¹).prod = c.2.1.prod
    rw [inverseWord_prod,inv_inv]
  rw [h]
  rcases c with ⟨i,w,hw⟩
  change (⟨i,(Word.equivPair (.inl i) w).tail,_⟩ : VertexCoset _) = ⟨i,w,hw⟩
  have hp : Word.equivPair (.inl i) w = ⟨1,w,hw⟩ := by
    apply (Word.equivPair (M := graphFactors (J := J) (blockGroup V E F X a)) (Sum.inl i)).symm.injective
    rw [Equiv.symm_apply_apply]
    simp [Word.equivPair_symm,Word.rcons]; split <;> first | rfl | contradiction
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Word.Pair.tail hp)))

/-- Internal assembly edges remain inside a single lifted coset. -/
theorem graphComponent_internal_edge (g : GAGroup (J := J) V E F X a) (i : I) (e : E i) :
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inl ⟨i,e⟩) false) =
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inl ⟨i,e⟩) true) :=
  (blockComponent_iff V E F X a i g _).mpr ⟨(p i).edgeGenerator e,rfl⟩

/-- Every actual tree connector projects to its actual tree edge at the
current group word. -/
theorem graphComponent_tree_edge (g : GAGroup (J := J) V E F X a) (k : BaseTreeEdge A) :
    (incidenceDevelopment (J := J) (blockGroup V E F X a) A src dst).Adj
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inr (.inl k)) false))
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inr (.inl k)) true)) := by
  apply (incidenceDevelopment_adj_iff_lift _ A src dst).mpr
  left
  refine ⟨inverseWord V E F X a g,k.1.1,k.1.2,k.2.1,rfl,?_⟩
  change blockComponent V E F X a k.1.2 (g * 1) = blockComponent V E F X a k.1.2 g
  rw [mul_one]

/-- Every actual chord connector projects to a directed genuine cyclic
factor multiplication in the incidence development. -/
theorem graphComponent_chord_edge (g : GAGroup (J := J) V E F X a) (j : J) :
    (incidenceDevelopment (J := J) (blockGroup V E F X a) A src dst).Adj
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inr (.inr j)) false))
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,.inr (.inr j)) true)) := by
  apply (incidenceDevelopment_adj_iff_lift _ A src dst).mpr
  right
  let w := inverseWord V E F X a g
  let z := inverseWord V E F X a (g * (of (M := graphFactors (J := J)
    (blockGroup V E F X a)) (chordGenerator (blockGroup V E F X a) j))⁻¹)
  refine ⟨w,z,j,?_,Or.inl ⟨rfl,rfl⟩⟩
  change z.prod = _ * w.prod
  dsimp only [z,w]
  rw [inverseWord_prod,inverseWord_prod,mul_inv_rev,inv_inv]

/-- The actual incidence graph quotient: every connector edge acts
between its cosets, and no internal edge is a connector. -/
theorem graphComponent_connector_iff (g : GAGroup (J := J) V E F X a)
    (k : AssemblyEdge E A (J := J)) :
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) false) ≠
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) true) ↔
      ∃ v : BaseTreeEdge A ⊕ J, k = .inr v := by
  rcases k with ⟨i,e⟩|k
  · simp [graphComponent_internal_edge V E F X a p A src dst P]
  · rcases k with k|j
    · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => (graphComponent_tree_edge V E F X a p A src dst P g k).ne⟩
    · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => (graphComponent_chord_edge V E F X a p A src dst P g j).ne⟩

#print axioms graphComponent_surj
#print axioms graphComponent_internal_edge
#print axioms graphComponent_tree_edge
#print axioms graphComponent_chord_edge
#print axioms graphComponent_connector_iff

end RandomThresholds.Pruning

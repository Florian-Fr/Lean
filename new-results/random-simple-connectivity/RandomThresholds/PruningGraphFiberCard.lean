import RandomThresholds.PruningGraphFreeProduct

/-! Exact size of actual developed coset fibers. A vertex space with
N vertices and finite group of size m has precisely m N lifted
vertices in each developed component. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i)

abbrev DevelopedFiber (c : VertexCoset (J := J) (blockGroup V E F X a)) :=
  {b : GAVertex (J := J) V E F X a // graphComponent V E F X a b = c}

theorem canonical_fiber_root (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    blockComponent V E F X a c.1 c.2.1.prod⁻¹ = c := by
  -- The canonical representative has coset tail c.2 by definition.
  change vertexCosetOf _ (inverseWord V E F X a c.2.1.prod⁻¹) c.1 = c
  rw [inverseWord_inv_prod]
  rcases c with ⟨i,w,hw⟩
  change (⟨i,(Word.equivPair (.inl i) w).tail,_⟩ : VertexCoset _) = ⟨i,w,hw⟩
  have hp : Word.equivPair (.inl i) w = ⟨1,w,hw⟩ := by
    apply (Word.equivPair (M := graphFactors (J := J) (blockGroup V E F X a)) (Sum.inl i)).symm.injective
    rw [Equiv.symm_apply_apply]
    simp [Word.equivPair_symm,Word.rcons]; split <;> first | rfl | contradiction
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Word.Pair.tail hp)))

noncomputable def fiberParameter (c : VertexCoset (J := J) (blockGroup V E F X a))
    (x : blockGroup V E F X a c.1 × V c.1) : DevelopedFiber V E F X a c :=
  ⟨(c.2.1.prod⁻¹ * blockEmbed (J := J) V E F X a c.1 x.1,⟨c.1,x.2⟩),by
    change blockComponent V E F X a c.1 _ = c
    exact (((blockComponent_iff V E F X a c.1 c.2.1.prod⁻¹ _).mpr ⟨x.1,rfl⟩).symm).trans
      (canonical_fiber_root V E F X a c)⟩

theorem fiberParameter_inj (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    Function.Injective (fiberParameter V E F X a c) := by
  intro x y h
  have he := congrArg Subtype.val h
  apply Prod.ext
  · apply blockEmbed_inj (J := J) V E F X a c.1
    apply mul_left_cancel (a := c.2.1.prod⁻¹)
    exact congrArg (fun z : GAVertex (J := J) V E F X a => z.1) he
  · exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp
      (congrArg (fun z : GAVertex (J := J) V E F X a => z.2) he)).2

theorem fiberParameter_surj (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    Function.Surjective (fiberParameter V E F X a c) := by
  rintro ⟨⟨g,i,v⟩,h⟩
  have hi : i = c.1 := congrArg Sigma.fst h
  subst i
  have hc : blockComponent V E F X a c.1 c.2.1.prod⁻¹ = blockComponent V E F X a c.1 g :=
    (canonical_fiber_root V E F X a c).trans h.symm
  obtain ⟨m,hm⟩ := (blockComponent_iff V E F X a c.1 _ _).mp hc
  refine ⟨(m,v),Subtype.ext ?_⟩
  exact Prod.ext hm.symm rfl

/-- Genuine equivalence between the actual fiber vertices and the
cartesian product of the local actual group and local base vertices. -/
noncomputable def developedFiberEquiv (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    blockGroup V E F X a c.1 × V c.1 ≃ DevelopedFiber V E F X a c :=
  Equiv.ofBijective _ ⟨fiberParameter_inj V E F X a c,fiberParameter_surj V E F X a c⟩

noncomputable instance developedFiber_finite [∀ i, Finite (V i)]
    [∀ i, Finite (blockGroup V E F X a i)]
    (c : VertexCoset (J := J) (blockGroup V E F X a)) : Finite (DevelopedFiber V E F X a c) :=
  Finite.of_equiv _ (developedFiberEquiv V E F X a c)

theorem developedFiber_card [∀ i, Finite (V i)]
    [∀ i, Finite (blockGroup V E F X a i)]
    (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    Nat.card (DevelopedFiber V E F X a c) =
      Nat.card (blockGroup V E F X a c.1) * Nat.card (V c.1) := by
  rw [← Nat.card_congr (developedFiberEquiv V E F X a c),Nat.card_prod]

#print axioms developedFiberEquiv
#print axioms developedFiber_card

end RandomThresholds.Pruning

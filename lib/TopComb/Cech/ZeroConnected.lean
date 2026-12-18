module

public import TopComb.Cech.Acyclic

/-!
# Connectedness from `Ȟ⁰`

A space `X` whose Čech cohomology `Ȟ⁰(X; 𝔽_p)` has rank one is connected: a separation of `X`
into two nonempty open and closed sets gives a map `X → {0, 1}` with a right inverse, so
`Ȟ⁰({0, 1}; 𝔽_p)`, which has rank two, is a direct summand of `Ȟ⁰(X; 𝔽_p)`. In particular a mod
`p` acyclic space (a mod `p` Čech cohomology `0`-disk `(X, ∅)`) is nonempty and connected. This
is the remark "mod `p` acyclic (and hence connected)" in the proof of Lemma IV.1.4 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 173.

* `Cech.two_le_rankENat_cohomology_bool`: `Ȟ⁰` of the two-point discrete space has rank at least
  two (its covering by points refines every covering, and the nerve of that covering has two
  vertices and no edges);
* `Cech.two_le_rankENat_cohomology_zero_of_not_preconnected`: `Ȟ⁰(X; 𝔽_p)` has rank at least two
  if `X` is not preconnected;
* `Cech.IsModCohomologyDisk.connectedSpace`: a mod `p` acyclic space is connected.
-/

@[expose] public section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u

section Bool

/-- The covering of the two-point discrete space `ULift Bool` by its points. -/
def boolCovering : Covering (ULift.{u} Bool) :=
  GCovering.ofSets (range fun b : ULift.{u} Bool => ({b} : Set (ULift.{u} Bool)))
    (by
      rintro _ ⟨b, rfl⟩
      exact (isOpen_discrete _ : IsOpen ({b} : Set (ULift.{u} Bool))))
    (eq_univ_of_forall fun b => mem_sUnion.2 ⟨{b}, ⟨b, rfl⟩, rfl⟩)

/-- The covering by points refines every covering of the two-point space, so it is terminal. -/
def isTerminalBoolCovering : IsTerminal boolCovering.{u} :=
  IsTerminal.ofUniqueHom (fun 𝒱 => homOfLE fun V hV => by
    obtain ⟨b, rfl⟩ := hV
    obtain ⟨U, hU, hb⟩ := 𝒱.exists_mem b
    exact ⟨U, hU, singleton_subset_iff.2 hb⟩) fun _ _ => Subsingleton.elim _ _

/-- The vertex `{b}` of the covering by points. -/
def boolVertex (b : ULift.{u} Bool) : boolCovering.{u}.Vertex :=
  ⟨{b}, ⟨b, rfl⟩, singleton_nonempty b⟩

theorem boolVertex_injective : Function.Injective boolVertex.{u} := fun _ _ h =>
  singleton_injective (congrArg GCovering.Vertex.val h)

/-- The nerve of the covering by points has no edges. -/
theorem isEmpty_realizationCell_one :
    IsEmpty (AbstractSimplicialComplex.RealizationCell boolCovering.{u}.nerve 1) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨⟨s, hs⟩, hcard⟩ := c
  obtain ⟨V, W, hVW, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨-, x, hx⟩ := GCovering.mem_nerve.1 hs
  have hxV : x ∈ V.val := mem_iInter₂.1 hx V (by simp)
  have hxW : x ∈ W.val := mem_iInter₂.1 hx W (by simp)
  obtain ⟨_, hb⟩ : ∃ b, ({b} : Set (ULift.{u} Bool)) = V.val := V.mem
  obtain ⟨_, hc⟩ : ∃ c, ({c} : Set (ULift.{u} Bool)) = W.val := W.mem
  refine hVW (GCovering.Vertex.ext ?_)
  rw [← hb] at hxV ⊢
  rw [← hc] at hxW ⊢
  rw [← mem_singleton_iff.1 hxV, ← mem_singleton_iff.1 hxW]

variable (p : ℕ) [Fact p.Prime]

/-- **`Ȟ⁰` of two points**: `Ȟ⁰({0, 1}; 𝔽_p)` has rank at least two. -/
theorem two_le_rankENat_cohomology_bool :
    2 ≤ rankENat (ZMod p)
      (cohomology PUnit.{1} (ULift.{u} Bool) ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
  have := isIso_ι_of_isTerminal isTerminalBoolCovering.{u}
    (cohomologyDiagram PUnit.{1} (ULift.{u} Bool) .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0)
  refine le_of_le_of_eq ?_ (rankENat_congr (asIso (colimit.ι (cohomologyDiagram PUnit.{1}
    (ULift.{u} Bool) .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) boolCovering)).toLinearEquiv)
  rw [cohomologyDiagram_obj, GCovering.subnerve_rel, GCovering.nerveRel_empty,
    Smith.relCohomology]
  simp only [Smith.rankENat_cohomology_eq]
  set K := boolCovering.{u}.nerve
  set C := Smith.relChainComplex K ⊥ (ZMod p)
  have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp)
  rw [rankENat_congr (C.isoHomologyι 0 0 ChainComplex.next_nat_zero hd).toLinearEquiv]
  have := isEmpty_realizationCell_one.{u}
  have hsub : Subsingleton (Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) 1) :=
    ⟨fun c => isEmptyElim c.cell⟩
  have hf : (C.sc 0).f = 0 := by
    have : Subsingleton ((C.sc 0).X₁) := by
      change Subsingleton (Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _)
        (ComplexShape.down ℕ |>.prev 0) →₀ ZMod p)
      rw [ChainComplex.prev]
      have : IsEmpty (Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) (0 + 1)) :=
        ⟨fun c => isEmptyElim c.cell⟩
      infer_instance
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  have := (C.sc 0).isIso_pOpcycles hf
  change 2 ≤ rankENat (ZMod p) ((C.sc 0).opcycles)
  rw [← rankENat_congr (asIso (C.sc 0).pOpcycles).toLinearEquiv]
  change 2 ≤ Cardinal.toENat (Module.rank (ZMod p)
    (Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) 0 →₀ ZMod p))
  rw [rank_finsupp_self]
  let c : ULift.{u} Bool → Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) 0 := fun b =>
    ⟨AbstractSimplicialComplex.RealizationCell.vertex K (boolVertex b), fun h => h.elim⟩
  have hc : Function.Injective c := fun b b' h => by
    have h' := congrArg (fun d : Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) 0 =>
      d.cell.1.1) h
    simp only [c, AbstractSimplicialComplex.RealizationCell.vertex_val,
      Finset.singleton_inj] at h'
    exact boolVertex_injective h'
  have h2 : (2 : Cardinal) ≤ Cardinal.mk (Smith.RelCell K (⊥ : PreAbstractSimplicialComplex _) 0) :=
    by
      have := Cardinal.mk_le_of_injective hc
      simpa using this
  have := OrderHomClass.mono Cardinal.toENat (Cardinal.lift_le.{0}.2 h2)
  simpa using this

end Bool

variable (p : ℕ) [Fact p.Prime]

/-- **A disconnected space has `Ȟ⁰` of rank at least two.** If `X` is not preconnected, a
separation gives a map `X → {0, 1}` with a right inverse, so `Ȟ⁰({0, 1}; 𝔽_p) → Ȟ⁰(X; 𝔽_p)` is
injective. -/
theorem two_le_rankENat_cohomology_zero_of_not_preconnected {X : Type u} [TopologicalSpace X]
    (hX : ¬ PreconnectedSpace X) :
    2 ≤ rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
  obtain ⟨A, hA, ⟨a, ha⟩, ⟨a', ha'⟩⟩ : ∃ A : Set X, IsClopen A ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
    by_contra! h
    refine hX (preconnectedSpace_iff_clopen.2 fun A hA => ?_)
    by_cases hne : A.Nonempty
    · exact Or.inr (compl_empty_iff.1 (h A hA hne))
    · exact Or.inl (not_nonempty_iff_eq_empty.1 hne)
  classical
  let f : X → ULift.{u} Bool := fun x => ULift.up (decide (x ∈ A))
  have hf : Continuous f := by
    refine continuous_discrete_rng.2 fun b => ?_
    rcases b with ⟨_ | _⟩
    · convert hA.compl.isOpen using 1
      ext x
      simp [f]
    · convert hA.isOpen using 1
      ext x
      simp [f]
  let s : ULift.{u} Bool → X := fun b => if b.down then a else a'
  have hfs : f ∘ s = id := funext fun b => by
    rcases b with ⟨_ | _⟩
    · simp only [f, s, Function.comp_apply, id]
      simp [show a' ∉ A from ha']
    · simp [f, s, ha]
  have h := (cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{0, u} (ZMod p)) (n := 0)
    (f := s) (g := f) continuous_of_discreteTopology (fun _ _ => rfl) hf (fun _ _ => rfl)
    (hfs ▸ continuous_id) (fun _ _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _)).symm.trans
      (cohomologyMap_eq_id .rel _ 0 (hfs ▸ continuous_id) _ hfs (empty_subset _))
  have hmono := mono_of_mono_fac h
  exact (two_le_rankENat_cohomology_bool p).trans
    (OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
      ((ModuleCat.mono_iff_injective _).mp hmono)))

/-- **Mod `p` acyclic spaces are connected** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Lemma IV.1.4, p. 173): if `Ȟ*(X; 𝔽_p) ≅ Ȟ*(pt; 𝔽_p)`, then `X` is nonempty and
connected. -/
theorem IsModCohomologyDisk.connectedSpace {X : Type u} [TopologicalSpace X]
    (hX : IsModCohomologyDisk p X ∅ 0) : ConnectedSpace X := by
  have hne : Nonempty X := nonempty_of_isModCohomologyDisk hX
  have : PreconnectedSpace X := by
    by_contra h
    have h2 := two_le_rankENat_cohomology_zero_of_not_preconnected p h
    rw [hX 0] at h2
    norm_num at h2
  exact { toNonempty := hne }

end TopComb.Cech

import RandomThresholds.ActualLeadingPairs

open Set Function
noncomputable section

namespace RandomThresholds.CanonicalWitnessTypes
open ActualWitnessPaths WitnessTransport WitnessCounting WitnessForest

variable {K : Type*} (typ : K → DiskType) (T : ∀ h, BalancedTemplate (typ h))

/-- The four exposed pools are genuine vertex colors: state, pole-A
    neighbor, pole-B neighbor, and neither. In particular the two
    weight-two pools must remain distinct. -/
def roleColor {D : DiskType} : Role D → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

def poolColor {N A B D : ℕ} : Pool N A B D → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

theorem blockMap_color {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) (x : Role (typ (q i))) :
    poolColor (blockMap typ q f i x) = roleColor x := by
  rcases x with x|(x|(x|x)) <;> rfl

/-- A collection of canonical rooted template representatives. This
    is the combinatorial property of choosing one representative per
    rooted pool-colored isomorphism type and having trivial
    color-preserving rooted automorphisms.
    It is independent of all random graph parameters. -/
def CanonicalTypes : Prop :=
  ∀ h h' (e : Role (typ h) ≃ Role (typ h')),
    (∀ x y, (T h').block.graph.Adj (e x) (e y) ↔ (T h).block.graph.Adj x y) →
    (∀ j : Fin 2, e (Sum.inl j) = Sum.inl j) →
    (∀ x, roleColor (e x) = roleColor x) →
    ∃ he : h=h', ∀ x, e x = cast (congrArg (fun h => Role (typ h)) he) x

/-- Two injections with equal images induce the unique matching
    equivalence of their source roles. -/
def matchingEquiv {A B W : Type*} (f : A ↪ W) (g : B ↪ W)
    (h : Set.range f = Set.range g) : A ≃ B :=
  (Equiv.ofInjective f f.injective).trans ((Set.equivOfEq h).trans (Equiv.ofInjective g g.injective).symm)

theorem matchingEquiv_apply {A B W : Type*} (f : A ↪ W) (g : B ↪ W)
    (h : Set.range f = Set.range g) (x : A) :
    g (matchingEquiv f g h x) = f x := by
  have hh : g (matchingEquiv f g h x) =
      ((Equiv.ofInjective g g.injective) (matchingEquiv f g h x)).val := rfl
  rw [hh]
  simp [matchingEquiv]

/-- Equal actual vertex images, tested graph images, and ordered state
    endpoints force equality of the canonical template and of every
    vertex role. There is no uncounted automorphism factor. -/
theorem canonical_image_unique (hc : CanonicalTypes typ T)
    {W : Type*} (h h' : K) (f : Role (typ h) ↪ W) (g : Role (typ h') ↪ W)
    (hV : Set.range f = Set.range g)
    (hG : (T h).block.graph.map f = (T h').block.graph.map g)
    (hR : ∀ j : Fin 2, f (Sum.inl j) = g (Sum.inl j))
    (col : W → Fin 4) (hF : ∀ x, col (f x) = roleColor x)
    (hC : ∀ x, col (g x) = roleColor x) :
    ∃ he : h=h', ∀ x, f x = g (cast (congrArg (fun h => Role (typ h)) he) x) := by
  let e := matchingEquiv f g hV
  have hE : ∀ x, g (e x) = f x := matchingEquiv_apply f g hV
  have hAdj : ∀ x y, (T h').block.graph.Adj (e x) (e y) ↔ (T h).block.graph.Adj x y := by
    intro x y
    rw [← SimpleGraph.map_adj_apply (f:=g),hE,hE,← hG,SimpleGraph.map_adj_apply]
  have hr : ∀ j : Fin 2, e (Sum.inl j) = Sum.inl j := by
    intro j
    exact g.injective ((hE _).trans (hR j))
  have hcol (x : Role (typ h)) : roleColor (e x) = roleColor x := by
    rw [← hC,← hF,hE]
  obtain ⟨he,hh⟩ := hc h h' e hAdj hr hcol
  refine ⟨he,?_⟩
  intro x
  exact (hE x).symm.trans (congrArg g (hh x))

/-- The actual block uses every role in its template. -/
theorem actualBlock_vertices_range {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    (actualBlock typ T q f i).vertices = Set.range (blockMap typ q f i) := by
  rw [actualBlock,mapBlock_vertices]
  have h : (T (q i)).block.vertices = Set.univ := by
    unfold Block.vertices
    rw [(T (q i)).roots_eq,(T (q i)).interior_eq,roleStates]
    ext x
    cases x <;> simp
  rw [h,Set.image_univ]

/-- Prefix state equality gives equality of directed block endpoints. -/
theorem blockMap_state_roles {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    blockMap typ q f i (Sum.inl 0) = actualState typ q f i.castSucc ∧
      blockMap typ q f i (Sum.inl 1) = actualState typ q f i.succ := ⟨rfl,rfl⟩

/-- Actual leading path blocks that coincide on the shared prefix
    have exactly the same canonical labelled type. -/
theorem leading_prefix_roles (hc : CanonicalTypes typ T)
    {k N A B D : ℕ} (q q' : Fin k → K)
    (f : Labellings typ q N A B D 1) (f' : Labellings typ q' N A B D 1)
    (i j : Fin k)
    (hv : (actualBlock typ T q f i).vertices = (actualBlock typ T q' f' j).vertices)
    (hg : (actualBlock typ T q f i).graph = (actualBlock typ T q' f' j).graph)
    (hl : actualState typ q f i.castSucc = actualState typ q' f' j.castSucc)
    (hr : actualState typ q f i.succ = actualState typ q' f' j.succ) :
    ∃ he : q i=q' j, ∀ x, blockMap typ q f i x =
      blockMap typ q' f' j (cast (congrArg (fun h => Role (typ h)) he) x) := by
  apply canonical_image_unique typ T hc (col:=poolColor)
  · rw [← actualBlock_vertices_range typ T,← actualBlock_vertices_range typ T]
    exact hv
  · exact hg
  · intro z
    fin_cases z
    · exact hl
    · exact hr
  · exact blockMap_color typ q f i
  · exact blockMap_color typ q' f' j

end RandomThresholds.CanonicalWitnessTypes

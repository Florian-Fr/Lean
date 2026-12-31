import RandomThresholds.PruningIncidenceTree

/-! Identify every actual adjacency of the developed incidence tree:
base spanning-tree edges preserve the group word, and each oriented
non-tree edge multiplies it by its corresponding free cyclic generator.
This verifies the concrete Bass–Serre graph formula. -/
namespace RandomThresholds.Pruning

open SimpleGraph Monoid.CoprodI

universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable (M : I → Type) [∀ i, Group (M i)] [∀ i, DecidableEq (M i)]

def chordGenerator (j : J) : graphFactors M (Sum.inr j : I ⊕ J) :=
  Multiplicative.ofAdd (1:ℤ)

omit [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq (M i)] in
theorem chordGenerator_ne_one (j : J) : chordGenerator M j ≠ 1 := by
  intro h
  have he := congrArg (@Multiplicative.toAdd ℤ) h
  change (1:ℤ) = 0 at he
  omega

/-- A forward step in an actual cyclic factor line multiplies the genuine
free-product group element by its corresponding canonical generator. -/
theorem chord_forward_mul {a b : GraphWord (J := J) M} {j : J}
    (h : chordWitnessPred M a b j) (hf : chordForward M a b j) :
    b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod := by
  have hhead : (Word.equivPair (Sum.inr j : I ⊕ J) b).head =
      chordGenerator M j * (Word.equivPair (Sum.inr j : I ⊕ J) a).head := by
    apply (@Multiplicative.toAdd ℤ).injective
    change chordHead M b j = 1 + chordHead M a j
    unfold chordForward at hf
    omega
  have hd := equal_tail_group_diff (graphFactors (J := J) M) (.inr j) b a h.1.symm
  rw [hhead,mul_inv_cancel_right] at hd
  calc
    b.prod = (b.prod*a.prod⁻¹)*a.prod := by group
    _ = _ := by rw [hd]

/-- Conversely the genuine generator multiplier is exactly a forward
step in the corresponding cyclic factor line and preserves its tail. -/
theorem chord_mul_forward {a b : GraphWord (J := J) M} {j : J}
    (h : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod) :
    chordWitnessPred M a b j ∧ chordForward M a b j := by
  obtain ⟨b',hb',ht,hh⟩ := same_tail_after_factor_mul (graphFactors M) (.inr j)
    (chordGenerator M j) a
  have he : b' = b := (Word.equiv (M := graphFactors M)).symm.injective (hb'.trans h.symm)
  subst b'
  have hforward : chordForward M a b j := by
    unfold chordForward chordHead
    rw [hh]
    have hmul := @toAdd_mul ℤ _ (Multiplicative.ofAdd (1:ℤ))
      ((Word.equivPair (Sum.inr j : I ⊕ J) a).head : Multiplicative ℤ)
    calc
      _ = 1 + @Multiplicative.toAdd ℤ ((Word.equivPair (Sum.inr j : I ⊕ J) a).head) := by omega
      _ = _ := hmul.symm
  exact ⟨⟨ht.symm,Or.inl hforward⟩,hforward⟩

variable (A : SimpleGraph I) (src dst : J → I)

/-- Exact undirected incidence lift specification, keeping actual
vertex-coset endpoints and genuine group-word labels. -/
def DevelopmentEdge (x y : VertexCoset (J := J) M) : Prop :=
  (∃ (w : GraphWord (J := J) M) (i j : I), A.Adj i j ∧
    x = vertexCosetOf M w i ∧ y = vertexCosetOf M w j) ∨
  (∃ (a b : GraphWord (J := J) M) (j : J),
    b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod ∧
    ((x = vertexCosetOf M a (src j) ∧ y = vertexCosetOf M b (dst j)) ∨
     (y = vertexCosetOf M a (src j) ∧ x = vertexCosetOf M b (dst j))))

/-- The retained coset connector in the expanded base tree collapses
exactly to its original vertex-group coset. -/
theorem retained_connector_same (w : GraphWord (J := J) M)
    (c : RetainedVertexCoset (J := J) M)
    (h : (incidencePartialGraph (J := J) M).Adj (.inl w) (.inr c)) :
    vertexCosetOf M w (unretainCoset M c).1 = unretainCoset M c := by
  rcases c with ⟨⟨i,tail,htail⟩,hi⟩
  cases i with
  | inl i =>
    change (⟨i,(Word.equivPair (.inl i) w).tail,(Word.equivPair (.inl i) w).fstIdx_ne⟩ :
      VertexCoset M) = ⟨i,tail,htail⟩
    congr 1
    exact Subtype.ext h
  | inr j => exact False.elim (hi ⟨j,rfl⟩)

theorem incidencePort_forward {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b))
    (hf : chordForward M a b (chordWitness M h)) :
    incidencePort M src dst (.inl a) (.inl b) h = src (chordWitness M h) := by
  simp [incidencePort,hf]
  rfl

theorem incidencePort_backward {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b))
    (hf : ¬ chordForward M a b (chordWitness M h)) :
    incidencePort M src dst (.inl a) (.inl b) h = dst (chordWitness M h) := by
  simp [incidencePort,hf]
  rfl

/-- Every actual expansion edge either is collapsed within a vertex
coset connector star or is exactly a base-tree/chord incidence lift. -/
theorem incidenceExpansion_edge_projects {x y : IncidenceExpandedVertex (J := J) M}
    (hxy : (incidenceExpansion M A src dst).Adj x y) :
    incidenceCollapse M x = incidenceCollapse M y ∨
      DevelopmentEdge M A src dst (incidenceCollapse M x) (incidenceCollapse M y) := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change (∃ h : x = y, (incidenceFiberGraph M A y).Adj (h ▸ u) v) ∨
    (∃ h : (incidencePartialGraph (J := J) M).Adj x y,
      u = incidencePort M src dst x y h ∧ v = incidencePort M src dst y x h.symm) at hxy
  rcases hxy with ⟨rfl,h⟩|⟨h,hu,hv⟩
  · cases x with
    | inl w => exact Or.inr (Or.inl ⟨w,u,v,h,rfl,rfl⟩)
    | inr c => exact False.elim h
  · cases x with
    | inl a =>
      cases y with
      | inl b =>
        right
        right
        let j := chordWitness M h
        have hvalid : chordWitnessPred M a b j := chordWitness_valid M h
        have hrev : chordWitness M h.symm = j := chordWitness_reverse M h
        rcases chordForward_or_reverse M hvalid with hf|hf
        · have hu' := incidencePort_forward M src dst h hf
          have hn' : ¬ chordForward M b a (chordWitness M h.symm) := by
            rw [hrev]
            exact chordForward_not_reverse M hf
          have hv' := incidencePort_backward M src dst h.symm hn'
          rw [hrev] at hv'
          refine ⟨a,b,j,chord_forward_mul M hvalid hf,Or.inl ⟨?_,?_⟩⟩
          · change vertexCosetOf M a u = _
            rw [hu,hu']
          · change vertexCosetOf M b v = _
            rw [hv,hv']
        · have hv' := incidencePort_forward M src dst h.symm (by rwa [hrev])
          rw [hrev] at hv'
          have hu' := incidencePort_backward M src dst h (chordForward_not_reverse M hf)
          refine ⟨b,a,j,chord_forward_mul M ⟨hvalid.1.symm,hvalid.2.symm⟩ hf,
            Or.inr ⟨?_,?_⟩⟩
          · change vertexCosetOf M b v = _
            rw [hv,hv']
          · change vertexCosetOf M a u = _
            rw [hu,hu']
      | inr c =>
        left
        change vertexCosetOf M a u = unretainCoset M c
        rw [hu]
        exact retained_connector_same M a c h
    | inr c =>
      cases y with
      | inl a =>
        left
        change unretainCoset M c = vertexCosetOf M a v
        rw [hv]
        exact (retained_connector_same M a c h.symm).symm
      | inr d => exact False.elim h

/-- Every specified base-tree/chord incidence lift comes from an actual
edge in the expanded graph. -/
theorem developmentEdge_lifts {x y : VertexCoset (J := J) M}
    (h : DevelopmentEdge M A src dst x y) :
    ∃ a b : IncidenceExpandedVertex (J := J) M,
      incidenceCollapse M a = x ∧ incidenceCollapse M b = y ∧
      (incidenceExpansion M A src dst).Adj a b := by
  rcases h with ⟨w,i,j,hij,rfl,rfl⟩|⟨a,b,j,hm,h⟩
  · exact ⟨⟨.inl w,i⟩,⟨.inl w,j⟩,rfl,rfl,Or.inl ⟨rfl,hij⟩⟩
  · have hforward := chord_mul_forward M hm
    have hp : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b) :=
      ⟨Sum.inr j,⟨j,rfl⟩,hforward.1.1,hforward.1.2⟩
    have hn : a ≠ b := fun h => hp.ne (congrArg Sum.inl h)
    have hw : chordWitness M hp = j := chordWitness_unique M hn (chordWitness_valid M hp) hforward.1
    have hr : chordWitness M hp.symm = j := (chordWitness_reverse M hp).trans hw
    have hu := incidencePort_forward M src dst hp (by rw [hw]; exact hforward.2)
    have hv := incidencePort_backward M src dst hp.symm (by
      rw [hr]; exact chordForward_not_reverse M hforward.2)
    rw [hw] at hu
    rw [hr] at hv
    have he : (incidenceExpansion M A src dst).Adj
        ⟨.inl a,src j⟩ ⟨.inl b,dst j⟩ := Or.inr ⟨hp,hu.symm,hv.symm⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl,he⟩
    · exact ⟨_,_,rfl,rfl,he.symm⟩

/-- The actual developed incidence graph has exactly the concrete
base-tree/chord lift formula. Quotient adjacency excludes loops;
the specified lifts below are proved never to be loops. -/
theorem incidenceDevelopment_adj_iff {x y : VertexCoset (J := J) M} :
    (incidenceDevelopment M A src dst).Adj x y ↔
      x ≠ y ∧ DevelopmentEdge M A src dst x y := by
  constructor
  · rintro ⟨hn,a,b,ha,hb,he⟩
    refine ⟨hn,?_⟩
    rcases incidenceExpansion_edge_projects M A src dst he with hh|hh
    · exact False.elim (hn (ha.symm.trans (hh.trans hb)))
    · rwa [ha,hb] at hh
  · rintro ⟨hn,h⟩
    obtain ⟨a,b,ha,hb,he⟩ := developmentEdge_lifts M A src dst h
    exact ⟨hn,a,b,ha,hb,he⟩

/-- No genuine incidence lift can be a loop, even when a chord has the
same source and target label: its nontrivial cyclic multiplier cannot
lie in the vertex group. -/
theorem developmentEdge_ne {x y : VertexCoset (J := J) M}
    (h : DevelopmentEdge M A src dst x y) : x ≠ y := by
  rcases h with ⟨w,i,j,hij,rfl,rfl⟩|⟨a,b,j,hm,h⟩
  · exact fun he => hij.ne (congrArg Sigma.fst he)
  · have hne (he : vertexCosetOf M a (src j) = vertexCosetOf M b (dst j)) : False := by
      have hl : src j = dst j := congrArg Sigma.fst he
      have htail : (Word.equivPair (Sum.inl (src j) : I ⊕ J) a).tail =
          (Word.equivPair (Sum.inl (src j) : I ⊕ J) b).tail := by
        have hh := congrArg (fun c : VertexCoset M => c.2.1) he
        change (Word.equivPair (Sum.inl (src j) : I ⊕ J) a).tail =
          (Word.equivPair (Sum.inl (dst j) : I ⊕ J) b).tail at hh
        rwa [← hl] at hh
      have hdiff := equal_tail_group_diff (graphFactors M) (.inl (src j)) b a htail.symm
      have hm' : b.prod*a.prod⁻¹ = of (M := graphFactors M) (chordGenerator M j) := by
        rw [hm,mul_inv_cancel_right]
      have hh := distinct_factors_intersect_one (graphFactors M)
        (show (Sum.inr j : I ⊕ J) ≠ Sum.inl (src j) by intro h; contradiction) _ _ (hm'.symm.trans hdiff)
      exact chordGenerator_ne_one M j hh.1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hne
    · exact fun h => hne h.symm

/-- Exact adjacency without any missing loop or positivity conditions. -/
theorem incidenceDevelopment_adj_iff_lift {x y : VertexCoset (J := J) M} :
    (incidenceDevelopment M A src dst).Adj x y ↔ DevelopmentEdge M A src dst x y :=
  (incidenceDevelopment_adj_iff M A src dst).trans
    ⟨And.right,fun h => ⟨developmentEdge_ne M A src dst h,h⟩⟩

#print axioms chord_forward_mul
#print axioms chord_mul_forward
#print axioms incidenceExpansion_edge_projects
#print axioms developmentEdge_lifts
#print axioms incidenceDevelopment_adj_iff_lift

end RandomThresholds.Pruning

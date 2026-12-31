import RandomThresholds.PruningIncidenceAdjacency
import RandomThresholds.PruningTreeCrossing

/-! Actual lifted incidence edge labels: each oriented developed edge has
one and only one label (base tree edge at a group word, or directed cyclic
chord generator application). Thus the simple Bass–Serre incidence tree
proved above really has no hidden loops or parallel lifts. -/
namespace RandomThresholds.Pruning

open SimpleGraph Monoid.CoprodI

universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable (M : I → Type) [∀ i, Group (M i)] [∀ i, DecidableEq (M i)]

omit [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq (M i)] in
theorem chord_mul_word_ne {a b : GraphWord (J := J) M} {j : J}
    (h : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod) : a ≠ b := by
  intro he
  subst b
  have hm : of (M := graphFactors M) (chordGenerator M j) = 1 :=
    mul_right_cancel (h.symm.trans (one_mul _).symm)
  apply chordGenerator_ne_one M j
  apply of_injective (M := graphFactors (J := J) M) (.inr j)
  exact hm.trans (map_one (of (M := graphFactors (J := J) M) (i := .inr j))).symm

theorem chord_mul_unique {a b : GraphWord (J := J) M} {j k : J}
    (h₁ : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod)
    (h₂ : b.prod = of (M := graphFactors M) (chordGenerator M k)*a.prod) :
    j = k := chordWitness_unique M (chord_mul_word_ne M h₁)
      (chord_mul_forward M h₁).1 (chord_mul_forward M h₂).1

theorem chord_mul_not_reverse {a b : GraphWord (J := J) M} {j k : J}
    (h₁ : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod)
    (h₂ : a.prod = of (M := graphFactors M) (chordGenerator M k)*b.prod) :
    False := by
  have h₁' := chord_mul_forward M h₁
  have h₂' := chord_mul_forward M h₂
  have he := chordWitness_unique M (chord_mul_word_ne M h₁) h₁'.1
    ⟨h₂'.1.1.symm,h₂'.1.2.symm⟩
  subst k
  exact chordForward_not_reverse M h₁'.2 h₂'.2

variable (A : SimpleGraph I) (src dst : J → I)

/-- Oriented lift labels for all base-tree edges and chord edges. -/
inductive IncidenceLift
  | base (w : GraphWord (J := J) M) (i k : I) (h : A.Adj i k)
  | forward (a b : GraphWord (J := J) M) (j : J)
      (h : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod)
  | backward (a b : GraphWord (J := J) M) (j : J)
      (h : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod)

variable {M A}

def IncidenceLift.firstWord : IncidenceLift (J := J) M A → GraphWord (J := J) M
  | .base w _ _ _ => w
  | .forward a _ _ _ => a
  | .backward _ b _ _ => b

def IncidenceLift.lastWord : IncidenceLift (J := J) M A → GraphWord (J := J) M
  | .base w _ _ _ => w
  | .forward _ b _ _ => b
  | .backward a _ _ _ => a

def IncidenceLift.firstLabel : IncidenceLift (J := J) M A → I
  | .base _ i _ _ => i
  | .forward _ _ j _ => src j
  | .backward _ _ j _ => dst j

def IncidenceLift.lastLabel : IncidenceLift (J := J) M A → I
  | .base _ _ j _ => j
  | .forward _ _ j _ => dst j
  | .backward _ _ j _ => src j

def IncidenceLift.expandedStart (l : IncidenceLift (J := J) M A) :
    IncidenceExpandedVertex (J := J) M :=
  let i : I := IncidenceLift.firstLabel (M := M) (A := A) src dst l
  ⟨.inl l.firstWord,i⟩

def IncidenceLift.expandedEnd (l : IncidenceLift (J := J) M A) :
    IncidenceExpandedVertex (J := J) M :=
  let i : I := IncidenceLift.lastLabel (M := M) (A := A) src dst l
  ⟨.inl l.lastWord,i⟩

def IncidenceLift.start (l : IncidenceLift (J := J) M A) : VertexCoset (J := J) M :=
  incidenceCollapse M (l.expandedStart src dst)

def IncidenceLift.finish (l : IncidenceLift (J := J) M A) : VertexCoset (J := J) M :=
  incidenceCollapse M (l.expandedEnd src dst)

theorem IncidenceLift.developmentEdge (l : IncidenceLift (J := J) M A) :
    DevelopmentEdge M A src dst (l.start src dst) (l.finish src dst) := by
  cases l with
  | base w i k h => exact Or.inl ⟨w,i,k,h,rfl,rfl⟩
  | forward a b j h => exact Or.inr ⟨a,b,j,h,Or.inl ⟨rfl,rfl⟩⟩
  | backward a b j h => exact Or.inr ⟨a,b,j,h,Or.inr ⟨rfl,rfl⟩⟩

/-- The actual labelled graph edge is present before contraction. -/
theorem IncidenceLift.expanded_adj (l : IncidenceLift (J := J) M A) :
    (incidenceExpansion M A src dst).Adj (l.expandedStart src dst) (l.expandedEnd src dst) := by
  have chordStep (a b : GraphWord (J := J) M) (j : J)
      (hm : b.prod = of (M := graphFactors M) (chordGenerator M j)*a.prod) :
      (incidenceExpansion M A src dst).Adj
        ⟨.inl a,src j⟩ ⟨.inl b,dst j⟩ := by
    have hforward := chord_mul_forward M hm
    have hp : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b) :=
      ⟨Sum.inr j,⟨j,rfl⟩,hforward.1.1,hforward.1.2⟩
    have hw : chordWitness M hp = j :=
      chordWitness_unique M (chord_mul_word_ne M hm) (chordWitness_valid M hp) hforward.1
    have hr : chordWitness M hp.symm = j := (chordWitness_reverse M hp).trans hw
    have hu := incidencePort_forward M src dst hp (by rw [hw]; exact hforward.2)
    have hv := incidencePort_backward M src dst hp.symm (by
      rw [hr]; exact chordForward_not_reverse M hforward.2)
    rw [hw] at hu
    rw [hr] at hv
    exact Or.inr ⟨hp,hu.symm,hv.symm⟩
  cases l with
  | base w i j h => exact Or.inl ⟨rfl,h⟩
  | forward a b j h => exact chordStep a b j h
  | backward a b j h => exact (chordStep a b j h).symm

/-- First and last group word/port coordinates determine an oriented
lift label, including its factor index and direction. -/
theorem IncidenceLift.eq_of_coords (l k : IncidenceLift (J := J) M A)
    (ha : l.firstWord = k.firstWord) (hb : l.lastWord = k.lastWord)
    (hi : l.firstLabel src dst = k.firstLabel src dst)
    (hj : l.lastLabel src dst = k.lastLabel src dst) : l = k := by
  cases l <;> cases k <;>
    simp only [IncidenceLift.firstWord,IncidenceLift.lastWord,
      IncidenceLift.firstLabel,IncidenceLift.lastLabel] at ha hb hi hj
  case base.base w i j h w' i' j' h' =>
    subst w'; subst i'; subst j'; rfl
  case base.forward w i j h a b k hk =>
    exact False.elim (chord_mul_word_ne M hk (ha.symm.trans hb))
  case base.backward w i j h a b k hk =>
    exact False.elim (chord_mul_word_ne M hk (hb.symm.trans ha))
  case forward.base a b j h w i k hk =>
    exact False.elim (chord_mul_word_ne M h (ha.trans hb.symm))
  case backward.base a b j h w i k hk =>
    exact False.elim (chord_mul_word_ne M h (hb.trans ha.symm))
  case forward.forward a b j h a' b' j' h' =>
    subst a'; subst b'
    have he := chord_mul_unique M h h'
    subst j'
    rfl
  case backward.backward a b j h a' b' j' h' =>
    subst a'; subst b'
    have he := chord_mul_unique M h h'
    subst j'
    rfl
  case forward.backward a b j h a' b' j' h' =>
    subst a'; subst b'
    exact False.elim (chord_mul_not_reverse M h h')
  case backward.forward a b j h a' b' j' h' =>
    subst a'; subst b'
    exact False.elim (chord_mul_not_reverse M h h')

/-- Extract the optional group word and port from a point of the
base expansion. Both are defined on every expanded vertex. -/
def expandedWord? (x : IncidenceExpandedVertex (J := J) M) : Option (GraphWord (J := J) M) :=
  match x.1 with
  | .inl w => some w
  | .inr _ => none

def expandedPort? (x : IncidenceExpandedVertex (J := J) M) : Option I :=
  match x with
  | ⟨.inl _,i⟩ => some i
  | ⟨.inr _,_⟩ => none

/-- Actual oriented lift label injectivity before contraction. -/
theorem IncidenceLift.eq_of_expandedEndpoints (l k : IncidenceLift (J := J) M A)
    (ha : l.expandedStart src dst = k.expandedStart src dst)
    (hb : l.expandedEnd src dst = k.expandedEnd src dst) : l = k :=
  l.eq_of_coords src dst k
    (Option.some.inj (congrArg expandedWord? ha))
    (Option.some.inj (congrArg expandedWord? hb))
    (Option.some.inj (congrArg expandedPort? ha))
    (Option.some.inj (congrArg expandedPort? hb))

/-- The final actual incidence quotient cannot identify two distinct
oriented lift labels, by the connected-cluster tree bridge theorem. -/
theorem IncidenceLift.eq_of_endpoints (hA : A.IsTree) (l k : IncidenceLift (J := J) M A)
    (ha : l.start src dst = k.start src dst)
    (hb : l.finish src dst = k.finish src dst) : l = k := by
  have hne := developmentEdge_ne M A src dst (l.developmentEdge src dst)
  have he := tree_quotient_crossing_unique (incidenceCollapse M)
    (incidenceExpansion_isTree M A src dst hA)
    (incidenceCollapse_fiber M A src dst)
    (l.expanded_adj src dst) (k.expanded_adj src dst) hne ha hb
  exact l.eq_of_expandedEndpoints src dst k he.1 he.2

/-- Every oriented edge of the actual Bass–Serre incidence development
has a unique genuine oriented lift label. -/
theorem incidenceDevelopment_existsUnique_lift (hA : A.IsTree)
    {x y : VertexCoset (J := J) M}
    (h : (incidenceDevelopment M A src dst).Adj x y) :
    ∃! l : IncidenceLift (J := J) M A, l.start src dst = x ∧ l.finish src dst = y := by
  have hd := (incidenceDevelopment_adj_iff_lift M A src dst).mp h
  have hex : ∃ l : IncidenceLift (J := J) M A,
      l.start src dst = x ∧ l.finish src dst = y := by
    rcases hd with ⟨w,i,j,ha,rfl,rfl⟩|⟨a,b,j,hm,h⟩
    · exact ⟨.base w i j ha,rfl,rfl⟩
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨.forward a b j hm,rfl,rfl⟩
      · exact ⟨.backward a b j hm,rfl,rfl⟩
  obtain ⟨l,hl⟩ := hex
  exact ⟨l,hl,fun k hk => k.eq_of_endpoints src dst hA l
    (hk.1.trans hl.1.symm) (hk.2.trans hl.2.symm)⟩

#print axioms chord_mul_word_ne
#print axioms chord_mul_not_reverse
#print axioms IncidenceLift.eq_of_endpoints
#print axioms incidenceDevelopment_existsUnique_lift

end RandomThresholds.Pruning

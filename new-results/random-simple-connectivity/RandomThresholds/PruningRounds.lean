import RandomThresholds.PruningFreeStep
import RandomThresholds.PruningBFS
import RandomThresholds.PruningMetric

/-! A finite scheduled family of face/edge collapses produces actual
intermediate complexes. Reverse rounds satisfy the checked shortcut-tree
metric hypotheses. -/
namespace RandomThresholds.Pruning

variable {V E F T : Type*} [DecidableEq E] [DecidableEq F]
variable {inc : E → F → Prop}

/-- The original state already omits the deleted root face of each disk.
A positive-depth pivot may meet its own face and earlier scheduled
faces, but cannot meet any unscheduled face. -/
structure PruningSchedule (S : FaceState inc) where
  remove : Finset F
  depth : F → ℕ
  pivot : F → E
  sub : remove ⊆ S.faces
  positive : ∀ f ∈ remove, 0 < depth f
  incident : ∀ f ∈ remove, inc (pivot f) f
  earlier : ∀ f ∈ remove, ∀ g ∈ S.faces, inc (pivot f) g →
    g = f ∨ (g ∈ remove ∧ depth g < depth f)

variable {S : FaceState inc} (P : PruningSchedule S)

def PruningSchedule.gone (n : ℕ) : Finset F := P.remove.filter fun f => P.depth f < n

def PruningSchedule.current (n : ℕ) : Finset F := P.remove.filter fun f => P.depth f = n

/-- Every earlier state has exactly its surviving original edges and faces.
The pivot condition proves closure under face incidence. -/
def PruningSchedule.state (n : ℕ) : FaceState inc where
  edges := S.edges \ (P.gone n).image P.pivot
  faces := S.faces \ P.gone n
  closed := by
    intro f hf e he
    obtain ⟨hfm,hfn⟩ := Finset.mem_sdiff.mp hf
    refine Finset.mem_sdiff.mpr ⟨S.closed f hfm e he,?_⟩
    intro hi
    obtain ⟨g,hg,hge⟩ := Finset.mem_image.mp hi
    have hg' := Finset.mem_filter.mp hg
    have h := P.earlier g hg'.1 f hfm (hge ▸ he)
    rcases h with rfl|⟨hfr,hlt⟩
    · exact hfn hg
    · exact hfn (Finset.mem_filter.mpr ⟨hfr,hlt.trans hg'.2⟩)

/-- All faces at depth n can really be removed in one simultaneous
free-edge round of the previously constructed state. -/
def PruningSchedule.round (n : ℕ) : FreeStep (P.state n) where
  remove := P.current n
  pivot := P.pivot
  sub := by
    intro f hf
    obtain ⟨hfr,hfd⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_sdiff.mpr ⟨P.sub hfr,fun h => (Nat.not_lt_of_ge hfd.ge) (Finset.mem_filter.mp h).2⟩
  incident := fun f hf => P.incident f (Finset.mem_filter.mp hf).1
  unique := by
    intro f hf g hg hinc
    obtain ⟨hfr,hfd⟩ := Finset.mem_filter.mp hf
    obtain ⟨hgm,hgn⟩ := Finset.mem_sdiff.mp hg
    rcases P.earlier f hfr g hgm hinc with h|⟨hgr,hlt⟩
    · exact h
    · exact False.elim (hgn (Finset.mem_filter.mpr ⟨hgr,hlt.trans_eq hfd⟩))

omit [DecidableEq E] in
theorem PruningSchedule.gone_succ (n : ℕ) :
    P.gone (n+1) = P.gone n ∪ P.current n := by
  ext f
  by_cases hf : f ∈ P.remove <;> simp [PruningSchedule.gone,PruningSchedule.current,hf]; omega

theorem PruningSchedule.round_reduced (n : ℕ) :
    (P.round n).reduced = P.state (n+1) := by
  cases S
  cases P
  simp only [FreeStep.reduced,PruningSchedule.round,PruningSchedule.state,
    PruningSchedule.gone_succ,Finset.image_union]
  congr 1 <;> ext e <;> simp <;> tauto

theorem PruningSchedule.state_zero : P.state 0 = S := by
  cases S
  cases P
  simp [PruningSchedule.state,PruningSchedule.gone]

omit [DecidableEq E] [DecidableEq F] in
theorem PruningSchedule.all_gone_of_depth_bound (D : ℕ)
    (hD : ∀ f ∈ P.remove, P.depth f < D) : P.gone D = P.remove := by
  ext f
  simp only [PruningSchedule.gone,Finset.mem_filter,and_iff_left_iff_imp]
  exact hD f

theorem PruningSchedule.state_eq_of_depth_bound (D : ℕ)
    (hD : ∀ f ∈ P.remove, P.depth f < D) :
    (P.state D).faces = S.faces \ P.remove ∧
      (P.state D).edges = S.edges \ P.remove.image P.pivot := by
  simp [PruningSchedule.state, P.all_gone_of_depth_bound D hD]

theorem PruningSchedule.edges_anti {m n : ℕ} (h : m ≤ n) :
    (P.state n).edges ⊆ (P.state m).edges := by
  intro e he
  obtain ⟨hem,hen⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_sdiff.mpr ⟨hem,?_⟩
  intro hi
  obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hi
  obtain ⟨hfR,hfm⟩ := Finset.mem_filter.mp hf
  exact hen (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hfR,hfm.trans_le h⟩,hfe⟩)

/-- Lift a disk-restricted dual schedule to the actual ambient state.
The chosen root is already absent. The pivot privacy condition is exactly
that every current face incident to a pivot lies in this disk. -/
noncomputable def PruningSchedule.fromDisk (S : FaceState inc) (disk : Finset F)
    (D : DiskSchedule (fun e (f : {f : F // f ∈ disk}) => inc e f.1))
    [Nonempty E]
    (hpos : ∀ f : {f : F // f ∈ disk}, f.1 ∈ S.faces → 0 < D.depth f)
    (hprivate : ∀ f : {f : F // f ∈ disk}, f.1 ∈ S.faces →
      ∀ g ∈ S.faces, inc (D.pivot f) g → g ∈ disk) :
    PruningSchedule S := by
  classical
  let depth (f : F) : ℕ := if h : f ∈ disk then D.depth ⟨f,h⟩ else 0
  let pivot (f : F) : E := if h : f ∈ disk then D.pivot ⟨f,h⟩ else Classical.choice inferInstance
  have hd (f : F) (hf : f ∈ disk) : depth f = D.depth ⟨f,hf⟩ := by
    dsimp [depth]
    rw [dite_eq_left hf]
  have hp (f : F) (hf : f ∈ disk) : pivot f = D.pivot ⟨f,hf⟩ := by
    dsimp [pivot]
    rw [dite_eq_left hf]
  exact {
    remove := disk ∩ S.faces
    depth := depth
    pivot := pivot
    sub := Finset.inter_subset_right
    positive := by
      intro f hf
      obtain ⟨hfd,hfs⟩ := Finset.mem_inter.mp hf
      rw [hd f hfd]
      exact hpos _ hfs
    incident := by
      intro f hf
      obtain ⟨hfd,hfs⟩ := Finset.mem_inter.mp hf
      rw [hp f hfd]
      exact (D.pivot_inc ⟨f,hfd⟩ (hpos _ hfs) ⟨f,hfd⟩).mpr (Or.inl rfl)
    earlier := by
      intro f hf g hgs hi
      obtain ⟨hfd,hfs⟩ := Finset.mem_inter.mp hf
      rw [hp f hfd] at hi
      have hgd := hprivate ⟨f,hfd⟩ hfs g hgs hi
      rcases (D.pivot_inc ⟨f,hfd⟩ (hpos _ hfs) ⟨g,hgd⟩).mp hi with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · right
        refine ⟨Finset.mem_inter.mpr ⟨hgd,hgs⟩,?_⟩
        rw [hd f hfd,hd g hgd,h]
        exact D.parent_earlier _ (hpos _ hfs)
  }

omit [DecidableEq E] in
/-- The actual lifted disk schedule finishes by its number of original
disk faces, if generated by breadth-first distances in the exclusive dual. -/
theorem PruningSchedule.fromDisk_depth_bound (S : FaceState inc) (disk : Finset F)
    (D : DiskSchedule (fun e (f : {f : F // f ∈ disk}) => inc e f.1))
    [Nonempty E]
    (hpos : ∀ f : {f : F // f ∈ disk}, f.1 ∈ S.faces → 0 < D.depth f)
    (hprivate : ∀ f : {f : F // f ∈ disk}, f.1 ∈ S.faces →
      ∀ g ∈ S.faces, inc (D.pivot f) g → g ∈ disk)
    (hD : ∀ f, D.depth f < disk.card) :
    ∀ f ∈ (PruningSchedule.fromDisk S disk D hpos hprivate).remove,
      (PruningSchedule.fromDisk S disk D hpos hprivate).depth f < disk.card := by
  classical
  intro f hf
  change f ∈ disk ∩ S.faces at hf
  have hfd := (Finset.mem_inter.mp hf).1
  change (if h : f ∈ disk then D.depth ⟨f,h⟩ else 0) < disk.card
  rw [dite_eq_left hfd]
  exact hD _

section ActualGraph

variable (G : TriangleGeometry V E F)

omit [DecidableEq E] [DecidableEq F] in
theorem TriangleGeometry.graph_mono {A B : Finset E} (h : A ⊆ B) :
    G.graph A ≤ G.graph B := by
  intro u v huv
  obtain ⟨e,he,hd⟩ := huv
  exact ⟨e,h he,hd⟩

variable {X : FaceState G.incident} (Q : PruningSchedule X)

theorem PruningSchedule.graph_shortcut (n : ℕ) {u v : V}
    (h : (G.graph (Q.state n).edges).Adj u v) :
    (G.graph (Q.state (n+1)).edges).Adj u v ∨
      ∃ w : V, (G.graph (Q.state (n+1)).edges).Adj u w ∧
        (G.graph (Q.state (n+1)).edges).Adj w v := by
  have hh := FreeStep.graph_shortcut G (Q.round n) h
  rwa [Q.round_reduced n] at hh

/-- Reverse the finite pruning schedule, adding back each round's pivot
edges as shortcuts. After D steps this sequence reaches the original graph. -/
def PruningSchedule.reverseGraphs (D : ℕ) (n : ℕ) : SimpleGraph V :=
  G.graph (Q.state (D-n)).edges

theorem PruningSchedule.reverseGraphs_mono (D n : ℕ) :
    Q.reverseGraphs G D n ≤ Q.reverseGraphs G D (n+1) :=
  G.graph_mono (Q.edges_anti (by omega))

theorem PruningSchedule.reverseGraphs_shortcut (D n : ℕ) {u v : V}
    (h : (Q.reverseGraphs G D (n+1)).Adj u v) :
    (Q.reverseGraphs G D n).Adj u v ∨
      ∃ w : V, (Q.reverseGraphs G D n).Adj u w ∧ (Q.reverseGraphs G D n).Adj w v := by
  by_cases hn : n < D
  · have hd : D-(n+1)+1 = D-n := by omega
    unfold PruningSchedule.reverseGraphs at *
    rw [← hd]
    exact Q.graph_shortcut G _ h
  · have h₀ : D-n = 0 := by omega
    have h₁ : D-(n+1) = 0 := by omega
    left
    simpa [PruningSchedule.reverseGraphs,h₀,h₁] using h

theorem PruningSchedule.reverseGraphs_last (D : ℕ) :
    Q.reverseGraphs G D D = G.graph X.edges := by
  simp [PruningSchedule.reverseGraphs,Q.state_zero]

theorem PruningSchedule.reverseGraphs_conn (D : ℕ)
    (hconn : (Q.reverseGraphs G D 0).Connected) (n : ℕ) :
    (Q.reverseGraphs G D n).Connected := by
  induction n with
  | zero => exact hconn
  | succ n ih => exact ih.mono (Q.reverseGraphs_mono G D n)

/-- Direct quantitative thin-triangle theorem for the original graph
after the actual schedule of free-edge collapses. The tree-of-pieces
covering data belong to the terminal graph; the reverse moves are proved,
not assumed. -/
theorem thin_triangle_after_pruning {A : SimpleGraph T} (hTree : A.IsTree)
    (φ : V → T) (rep : T → V) (hrep : ∀ x, rep (φ x) = x)
    (D K : ℕ) (hconn : (Q.reverseGraphs G D 0).Connected)
    (hpiece : ∀ ⦃u v : V⦄, (Q.reverseGraphs G D 0).Adj u v →
      A.Adj (φ u) (φ v) ∨ ∃ w : T,
        A.Adj (φ u) w ∧ A.Adj w (φ v) ∧
          ((Q.reverseGraphs G D 0).dist (rep w) u ≤ K ∨
            (Q.reverseGraphs G D 0).dist (rep w) v ≤ K))
    {x y z : V}
    (p : (G.graph X.edges).Walk x y) (hp : p.length = (G.graph X.edges).dist x y)
    (q : (G.graph X.edges).Walk x z) (r : (G.graph X.edges).Walk z y)
    {a : V} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (G.graph X.edges).dist a b ≤ 3*(K+D) := by
  have heq := Q.reverseGraphs_last G D
  revert p q r
  rw [← heq]
  intro p hp q r ha
  exact thin_triangle_after_piece_shortcuts φ rep hTree (Q.reverseGraphs G D)
    (Q.reverseGraphs_conn G D hconn) (Q.reverseGraphs_mono G D)
    (Q.reverseGraphs_shortcut G D) hrep K D hpiece p hp q r ha

end ActualGraph

#print axioms PruningSchedule.state
#print axioms PruningSchedule.round
#print axioms PruningSchedule.round_reduced
#print axioms PruningSchedule.reverseGraphs_shortcut
#print axioms thin_triangle_after_pruning
#print axioms PruningSchedule.fromDisk
#print axioms PruningSchedule.fromDisk_depth_bound

end RandomThresholds.Pruning

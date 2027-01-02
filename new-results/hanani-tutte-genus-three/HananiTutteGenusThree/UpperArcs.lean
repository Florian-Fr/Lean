import HananiTutteGenusThree.PLArc

/-!
# Embedded PL arcs along dart walks in a ribbon surface

For any finite `RibbonData`, a simple walk of darts gives a closed PL arc in the actual
triangulated ribbon surface: it runs through the vertex centre, left port, edge centre and
opposite port of each dart. Two such arcs whose walks use no common edge meet exactly at the
vertex centres common to both walks. This turns combinatorial crossing data into actual
intersection sets.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F] (R : RibbonData D V E F)

local notation "Pt" => RibbonData.Point D V E F

/-- A nonempty walk of darts: the head of each dart is the tail of the next. -/
structure DartWalk where
  r : Nat
  r_pos : 0<r
  ds : Nat → D
  chain : ∀ i, i+1<r → R.vertex (R.rev (ds i)) = R.vertex (ds (i+1))

namespace DartWalk

variable {R} (w : DartWalk R)

/-- The `i`-th vertex of the walk, for `0 ≤ i ≤ r`. -/
def vtx (i : Nat) : V := if i<w.r then R.vertex (w.ds i) else R.vertex (R.rev (w.ds (w.r-1)))

theorem vtx_lt {i : Nat} (hi : i<w.r) : w.vtx i = R.vertex (w.ds i) := by simp [vtx,hi]

theorem vtx_succ {i : Nat} (hi : i<w.r) : R.vertex (R.rev (w.ds i)) = w.vtx (i+1) := by
  by_cases h : i+1<w.r
  · rw [w.chain i h,w.vtx_lt h]
  · have : i = w.r-1 := by omega
    subst this
    simp [vtx,show ¬ (w.r-1+1<w.r) by omega]

/-- The walk's vertices are pairwise distinct. -/
def Simple : Prop := ∀ i j, i≤w.r → j≤w.r → w.vtx i = w.vtx j → i = j

/-- The subdivision nodes: vertex centre, port, edge centre, opposite port, next vertex, ... -/
def node (i : Nat) : Pt :=
  match i%4 with
  | 0 => .vertex (w.vtx (i/4))
  | 1 => .l (w.ds (i/4))
  | 2 => .edge (R.edge (w.ds (i/4)))
  | _ => .l (R.rev (w.ds (i/4)))

theorem node0 {i : Nat} (h : i%4=0) : w.node i = .vertex (w.vtx (i/4)) := by
  simp only [node,h]
theorem node1 {i : Nat} (h : i%4=1) : w.node i = .l (w.ds (i/4)) := by
  simp only [node,h]
theorem node2 {i : Nat} (h : i%4=2) : w.node i = .edge (R.edge (w.ds (i/4))) := by
  simp only [node,h]
theorem node3 {i : Nat} (h : i%4=3) : w.node i = .l (R.rev (w.ds (i/4))) := by
  simp only [node,h]

def nodeF : Fin (4*w.r+1) → Pt := fun i => w.node i.val

theorem vertexAt_nodeF {i : Nat} (hi : i≤4*w.r) : vertexAt w.nodeF i = w.node i := by
  simp [vertexAt,nodeF,Nat.mod_eq_of_lt (show i<4*w.r+1 by omega)]

theorem dart_eq_of_vertex {i j : Nat} (hs : w.Simple) (hi : i<w.r) (hj : j<w.r)
    (h : w.ds i = w.ds j) : i = j :=
  hs i j (by omega) (by omega) (by rw [w.vtx_lt hi,w.vtx_lt hj,h])

theorem dart_ne_rev {i j : Nat} (hs : w.Simple) (hi : i<w.r) (hj : j<w.r)
    (h : w.ds i = R.rev (w.ds j)) : False := by
  have h1 : i = j+1 := hs i (j+1) (by omega) (by omega) (by rw [w.vtx_lt hi,h,w.vtx_succ hj])
  have h2 : R.rev (w.ds i) = w.ds j := by rw [h,R.rev_rev]
  have h3 : i+1 = j := hs (i+1) j (by omega) (by omega)
    (by rw [← w.vtx_succ hi,h2,w.vtx_lt hj])
  omega

theorem edge_eq {i j : Nat} (hs : w.Simple) (hi : i<w.r) (hj : j<w.r)
    (h : R.edge (w.ds i) = R.edge (w.ds j)) : i = j := by
  rcases (R.edge_fibre (w.ds j) (w.ds i)).1 h with h'|h'
  · exact w.dart_eq_of_vertex hs hi hj h'
  · exact (w.dart_ne_rev hs hi hj h').elim

theorem nodeF_injective (hs : w.Simple) : Function.Injective w.nodeF := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only [nodeF] at h
  apply Fin.ext
  simp only
  have bi : i%4≠0 → i/4<w.r := fun h => by omega
  have bj : j%4≠0 → j/4<w.r := fun h => by omega
  suffices key : i/4 = j/4 ∧ i%4 = j%4 by omega
  have ri : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  have rj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases ri with a|a|a|a <;> rcases rj with b|b|b|b
  all_goals (first | rw [w.node0 a] at h | rw [w.node1 a] at h | rw [w.node2 a] at h |
    rw [w.node3 a] at h)
  all_goals (first | rw [w.node0 b] at h | rw [w.node1 b] at h | rw [w.node2 b] at h |
    rw [w.node3 b] at h)
  all_goals simp only [reduceCtorEq,RibbonData.Point.vertex.injEq,RibbonData.Point.l.injEq,
    RibbonData.Point.edge.injEq] at h
  · exact ⟨hs _ _ (by omega) (by omega) h,by omega⟩
  · exact ⟨w.dart_eq_of_vertex hs (bi (by omega)) (bj (by omega)) h,by omega⟩
  · exact (w.dart_ne_rev hs (bi (by omega)) (bj (by omega)) h).elim
  · exact ⟨w.edge_eq hs (bi (by omega)) (bj (by omega)) h,by omega⟩
  · exact (w.dart_ne_rev hs (bj (by omega)) (bi (by omega)) h.symm).elim
  · have h' : w.ds (i/4) = w.ds (j/4) := by
      have := congrArg R.rev h; simpa using this
    exact ⟨w.dart_eq_of_vertex hs (bi (by omega)) (bj (by omega)) h',by omega⟩

theorem surface_pair {a b : Pt} (k : Fin 6) (d : D) (h : ({a,b} : Finset Pt) ⊆ R.triangle k d) :
    ({a,b} : Finset Pt) ∈ R.surface :=
  (R.mem_surface _).2 ⟨by simp,k,d,h⟩

theorem node_edge {i : Nat} (hi : i<4*w.r) : ({w.node i,w.node (i+1)} : Finset Pt) ∈ R.surface := by
  have hq : i/4<w.r := by omega
  have ri : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases ri with a|a|a|a
  · rw [w.node0 a,w.node1 (show (i+1)%4=1 by omega),show (i+1)/4=i/4 by omega,w.vtx_lt hq]
    exact surface_pair 0 (w.ds (i/4))
      (by simp [RibbonData.triangle,RibbonData.triple,Finset.insert_subset_iff])
  · rw [w.node1 a,w.node2 (show (i+1)%4=2 by omega),show (i+1)/4=i/4 by omega]
    exact surface_pair 2 (w.ds (i/4))
      (by simp [RibbonData.triangle,RibbonData.triple,Finset.insert_subset_iff])
  · rw [w.node2 a,w.node3 (show (i+1)%4=3 by omega),show (i+1)/4=i/4 by omega]
    have he : R.edge (R.rev (w.ds (i/4))) = R.edge (w.ds (i/4)) :=
      (R.edge_fibre (w.ds (i/4)) (R.rev (w.ds (i/4)))).2 (.inr rfl)
    rw [← he]
    exact surface_pair 2 (R.rev (w.ds (i/4)))
      (by simp [RibbonData.triangle,RibbonData.triple,Finset.insert_subset_iff])
  · rw [w.node3 a,w.node0 (show (i+1)%4=0 by omega),show (i+1)/4=i/4+1 by omega,
      ← w.vtx_succ hq,Finset.pair_comm]
    exact surface_pair 0 (R.rev (w.ds (i/4)))
      (by simp [RibbonData.triangle,RibbonData.triple,Finset.insert_subset_iff])

/-- A simple dart walk gives an actual closed PL arc in the ribbon surface. -/
theorem exists_arc (hs : w.Simple) :
    ∃ g : C(Icc (0:ℝ) ((4*w.r:Nat):ℝ),Poly R.surface),
      Topology.IsClosedEmbedding g ∧
      (∀ i : Fin (4*w.r+1), ∀ t : Icc (0:ℝ) ((4*w.r:Nat):ℝ), t.val=i.val →
        (g t).val.val = Finsupp.single (w.node i.val) 1) ∧
      (∀ t : Icc (0:ℝ) ((4*w.r:Nat):ℝ), ∃ k<4*w.r,
        (g t).val.val.support ⊆ {w.node k,w.node (k+1)}) := by
  obtain ⟨g,h1,-,h3,h4⟩ := exists_embedded_PL_arc w.nodeF R.surface (by have := w.r_pos; omega)
    (w.nodeF_injective hs) (fun k hk => by
      rw [w.vertexAt_nodeF hk.le,w.vertexAt_nodeF (by omega)]
      exact w.node_edge hk)
  refine ⟨g,h1,h3,fun t => ?_⟩
  obtain ⟨k,hk,-,hs'⟩ := h4 t
  exact ⟨k,hk,by rwa [w.vertexAt_nodeF hk.le,w.vertexAt_nodeF (by omega)] at hs'⟩

/-- The edge owning a non-vertex node. -/
def ownerEdge : Pt → Option E
  | .l d => some (R.edge d)
  | .edge e => some e
  | _ => none

theorem node_owner (i : Nat) (h0 : i%4≠0) :
    ownerEdge (R := R) (w.node i) = some (R.edge (w.ds (i/4))) := by
  have ri : i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases ri with a|a|a
  · rw [w.node1 a]; rfl
  · rw [w.node2 a]; rfl
  · rw [w.node3 a]; simp only [ownerEdge,Option.some.injEq]
    exact (R.edge_fibre _ _).2 (.inr rfl)

theorem node_vertex (i : Nat) (h0 : i%4=0) : w.node i = .vertex (w.vtx (i/4)) := w.node0 h0

theorem node_cases (i : Nat) (hi : i≤4*w.r) :
    (i%4=0 ∧ w.node i = .vertex (w.vtx (i/4))) ∨
      (i%4≠0 ∧ i/4<w.r ∧ ownerEdge (R := R) (w.node i) = some (R.edge (w.ds (i/4)))) := by
  by_cases h0 : i%4=0
  · exact .inl ⟨h0,w.node_vertex i h0⟩
  · exact .inr ⟨h0,by omega,w.node_owner i h0⟩

end DartWalk

/-- The actual point of the surface at a vertex centre. -/
noncomputable def vertexSite (a : V) : Poly R.surface :=
  ⟨(⊤ : AbstractSimplicialComplex Pt).vertex (.vertex a),
    by change ((⊤ : AbstractSimplicialComplex Pt).vertex (RibbonData.Point.vertex a)).val.support
          ∈ R.surface
       rw [support_vertex]
       exact R.singleton_mem_surface _⟩

@[simp] theorem support_vertexSite (a : V) :
    (vertexSite R a).val.val.support = {RibbonData.Point.vertex a} :=
  support_vertex _ _

theorem vertexSite_injective : Function.Injective (vertexSite R) := by
  intro a b h
  have h' := congrArg (fun x : Poly R.surface => x.val.val.support) h
  simpa only [support_vertexSite,Finset.singleton_inj,RibbonData.Point.vertex.injEq] using h'

theorem vertexSite_of_support (x : Poly R.surface) (a : V)
    (h : x.val.val.support = {RibbonData.Point.vertex a}) : x = vertexSite R a := by
  apply Subtype.ext
  exact Realization.eq_vertex_of_support_eq _ x.val h

theorem vertexSite_eq_single (a : V) :
    (vertexSite R a).val.val = Finsupp.single (RibbonData.Point.vertex a) 1 := by
  change ((⊤ : AbstractSimplicialComplex Pt).vertex (RibbonData.Point.vertex a)).val = _
  rfl

/-- An arc along a walk, with its integer-node and support properties. -/
structure WalkArc (w : DartWalk R) where
  g : C(Icc (0:ℝ) ((4*w.r:Nat):ℝ),Poly R.surface)
  emb : Topology.IsClosedEmbedding g
  integer : ∀ i : Fin (4*w.r+1), ∀ t : Icc (0:ℝ) ((4*w.r:Nat):ℝ), t.val=i.val →
    (g t).val.val = Finsupp.single (w.node i.val) 1
  support : ∀ t : Icc (0:ℝ) ((4*w.r:Nat):ℝ), ∃ k<4*w.r,
    (g t).val.val.support ⊆ {w.node k,w.node (k+1)}

noncomputable def walkArc (w : DartWalk R) (hs : w.Simple) : WalkArc R w :=
  let h := w.exists_arc hs
  ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2⟩

namespace WalkArc

variable {R} {w : DartWalk R} (A : WalkArc R w)

def param (i : Nat) (hi : i≤4*w.r) : Icc (0:ℝ) ((4*w.r:Nat):ℝ) :=
  ⟨(i:ℝ),by constructor <;> simp; exact_mod_cast hi⟩

/-- The arc passes through the `i`-th walk vertex at parameter `4i`. -/
theorem at_vertex (i : Nat) (hi : i≤w.r) :
    A.g (param (4*i) (by omega)) = vertexSite R (w.vtx i) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [vertexSite_eq_single,A.integer ⟨4*i,by omega⟩ _ rfl]
  simp only
  rw [w.node0 (by omega),show 4*i/4 = i by omega]

/-- A vertex centre lies on the arc exactly when it is a vertex of the walk. -/
theorem mem_range_vertexSite (a : V) :
    vertexSite R a ∈ range A.g ↔ ∃ i ≤ w.r, w.vtx i = a := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk,hs⟩ := A.support t
    rw [ht,support_vertexSite,Finset.singleton_subset_iff] at hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    have hnode : ∀ i ≤ 4*w.r, RibbonData.Point.vertex a = w.node i → ∃ j ≤ w.r, w.vtx j = a := by
      intro i hi he
      rcases w.node_cases i hi with ⟨h0,hn⟩|⟨h0,_,ho⟩
      · rw [hn] at he
        simp only [RibbonData.Point.vertex.injEq] at he
        exact ⟨i/4,by omega,he.symm⟩
      · rw [← he] at ho
        simp [DartWalk.ownerEdge] at ho
    rcases hs with h|h
    · exact hnode k hk.le h
    · exact hnode (k+1) hk h
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,A.at_vertex i hi⟩

/-- Two arcs along edge-disjoint walks meet exactly at their common vertex centres. -/
theorem inter_eq {w' : DartWalk R} (A' : WalkArc R w')
    (hdisj : ∀ i j, i<w.r → j<w'.r → R.edge (w.ds i) ≠ R.edge (w'.ds j)) :
    range A.g ∩ range A'.g =
      vertexSite R '' {a | (∃ i ≤ w.r, w.vtx i = a) ∧ ∃ j ≤ w'.r, w'.vtx j = a} := by
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    obtain ⟨k,hk,hs⟩ := A.support t
    obtain ⟨j,hj,hs'⟩ := A'.support u
    rw [hu] at hs'
    -- every support element is a common node, hence a vertex centre
    have hvert : ∀ y ∈ (A.g t).val.val.support, ∃ a : V, y = .vertex a ∧
        (∃ i ≤ w.r, w.vtx i = a) ∧ ∃ i ≤ w'.r, w'.vtx i = a := by
      intro y hy
      have h1 := hs hy
      have h2 := hs' hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
      obtain ⟨i,hi,hyi⟩ : ∃ i ≤ 4*w.r, y = w.node i := by
        rcases h1 with h|h
        · exact ⟨k,hk.le,h⟩
        · exact ⟨k+1,hk,h⟩
      obtain ⟨i',hi',hyi'⟩ : ∃ i ≤ 4*w'.r, y = w'.node i := by
        rcases h2 with h|h
        · exact ⟨j,hj.le,h⟩
        · exact ⟨j+1,hj,h⟩
      rcases w.node_cases i hi with ⟨h0,hn⟩|⟨h0,hq,ho⟩
      · rcases w'.node_cases i' hi' with ⟨h0',hn'⟩|⟨h0',hq',ho'⟩
        · refine ⟨w.vtx (i/4),hyi.trans hn,⟨i/4,by omega,rfl⟩,i'/4,by omega,?_⟩
          have := hyi.symm.trans hyi'
          rw [hn,hn'] at this
          simp only [RibbonData.Point.vertex.injEq] at this
          exact this.symm
        · rw [← hyi',hyi,hn] at ho'
          simp [DartWalk.ownerEdge] at ho'
      · rcases w'.node_cases i' hi' with ⟨h0',hn'⟩|⟨h0',hq',ho'⟩
        · rw [← hyi,hyi',hn'] at ho
          simp [DartWalk.ownerEdge] at ho
        · rw [← hyi,hyi'] at ho
          rw [ho] at ho'
          simp only [Option.some.injEq] at ho'
          exact (hdisj _ _ hq hq' ho').elim
    have hne : (A.g t).val.val.support.Nonempty :=
      (R.surface.isRelLowerSet_faces (A.g t).prop).1
    obtain ⟨y,hy⟩ := hne
    obtain ⟨a,rfl,ha,ha'⟩ := hvert y hy
    have hsupp : (A.g t).val.val.support = {RibbonData.Point.vertex a} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hy,?_⟩
      intro z hz
      obtain ⟨b,rfl,hb,-⟩ := hvert z hz
      -- two vertex nodes in one segment coincide
      have h1 := hs hz
      have h2 := hs hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
      have hv : ∀ i ≤ 4*w.r, ∀ c : V, RibbonData.Point.vertex c = w.node i → i%4=0 := by
        intro i hi c he
        rcases w.node_cases i hi with ⟨h0,_⟩|⟨_,_,ho⟩
        · exact h0
        · rw [← he] at ho; simp [DartWalk.ownerEdge] at ho
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · rw [h1,h2]
      · have := hv k hk.le _ h1; have := hv (k+1) hk _ h2; omega
      · have := hv (k+1) hk _ h1; have := hv k hk.le _ h2; omega
      · rw [h1,h2]
    exact ⟨a,⟨ha,ha'⟩,(vertexSite_of_support R _ a hsupp).symm⟩
  · rintro ⟨a,⟨⟨i,hi,rfl⟩,⟨j,hj,hj'⟩⟩,rfl⟩
    refine ⟨(A.mem_range_vertexSite _).2 ⟨i,hi,rfl⟩,(A'.mem_range_vertexSite _).2 ⟨j,hj,hj'⟩⟩

end WalkArc

end HananiTutteGenusThree.Upper

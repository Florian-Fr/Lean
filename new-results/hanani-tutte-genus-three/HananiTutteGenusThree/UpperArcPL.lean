import HananiTutteGenusThree.UpperStarChart
import HananiTutteGenusThree.UpperTransversal

/-!
# PL arcs near a vertex, and transversal crossings

For the PL arc along a simple dart walk, a point of the open star of an interior vertex of the
walk lies on the arc exactly when its barycentric coordinates are supported on the vertex and
the two ports used by the walk. At a vertex of degree four where two walks use alternating
ports, the vertex-star chart therefore sends the two arcs to the two axes: the arcs cross
transversally.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Grid
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Generic

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F] (R : RibbonData D V E F)

local notation "Pt" => RibbonData.Point D V E F

/-- A walk arc with its explicit PL coordinates. -/
structure WalkArcPL (w : DartWalk R) extends WalkArc R w where
  coordEq : ∀ t : Icc (0:ℝ) ((4*w.r:Nat):ℝ), coord R.surface (g t) = arcCoord w.nodeF t.val

noncomputable def walkArcPL (w : DartWalk R) (hs : w.Simple) : WalkArcPL R w :=
  let h := exists_embedded_PL_arc w.nodeF R.surface (by have := w.r_pos; omega)
    (w.nodeF_injective hs) (fun k hk => by
      rw [w.vertexAt_nodeF hk.le,w.vertexAt_nodeF (by omega)]
      exact w.node_edge hk)
  { g := Classical.choose h
    emb := (Classical.choose_spec h).1
    integer := (Classical.choose_spec h).2.2.1
    support := fun t => by
      obtain ⟨k,hk,-,hs'⟩ := (Classical.choose_spec h).2.2.2 t
      exact ⟨k,hk,by rwa [w.vertexAt_nodeF hk.le,w.vertexAt_nodeF (by omega)] at hs'⟩
    coordEq := (Classical.choose_spec h).2.1 }

theorem sum_two (K : PreAbstractSimplicialComplex Pt) (u : Poly K) {p q : Pt} (hpq : p ≠ q)
    (h : u.val.val.support ⊆ {p,q}) : u.val.val p + u.val.val q = 1 := by
  have hs := Realization.sum_eq_one _ u.val
  rw [Finsupp.sum_of_support_subset _ h _ (fun _ _ => rfl)] at hs
  rw [Finset.sum_insert (by simp [hpq]),Finset.sum_singleton] at hs
  exact hs

variable {R} {w : DartWalk R}

theorem node_at_vtx (hs : w.Simple) {i j : Nat} (hi : i ≤ w.r) (hj : j ≤ 4*w.r)
    (h : w.node j = .vertex (w.vtx i)) : j = 4*i := by
  rcases w.node_cases j hj with ⟨h0,hn⟩|⟨_,_,ho⟩
  · rw [hn] at h
    simp only [RibbonData.Point.vertex.injEq] at h
    have := hs _ _ (by omega) hi h
    omega
  · rw [h] at ho; simp [DartWalk.ownerEdge] at ho

theorem rev_ne_next (hs : w.Simple) {i : Nat} (hi0 : 0 < i) (hir : i < w.r) :
    R.rev (w.ds (i-1)) ≠ w.ds i := by
  intro h
  have h1 := w.vtx_succ (i := i) hir
  rw [← h,R.rev_rev,← w.vtx_lt (by omega : i-1 < w.r)] at h1
  have := hs (i-1) (i+1) (by omega) (by omega) h1
  omega

/-- The trace of a PL walk arc in the open star of an interior vertex. -/
theorem WalkArcPL.mem_range_iff (A : WalkArcPL R w) (hs : w.Simple) {i : Nat} (hi0 : 0 < i)
    (hir : i < w.r) (u : Poly R.surface) (hu : 0 < u.val.val (.vertex (w.vtx i))) :
    u ∈ range A.g ↔ ∀ z, z ∉ ({.vertex (w.vtx i),.l (R.rev (w.ds (i-1))),.l (w.ds i)} :
      Finset Pt) → u.val.val z = 0 := by
  have hv : (RibbonData.Point.vertex (w.vtx i) : Pt) ∈ u.val.val.support :=
    Finsupp.mem_support_iff.2 hu.ne'
  have n0 : w.node (4*i) = .vertex (w.vtx i) := by
    rw [w.node0 (by omega)]; congr 2; omega
  have n1 : w.node (4*i+1) = .l (w.ds i) := by
    rw [w.node1 (by omega)]; congr 2; omega
  have n3 : w.node (4*i-1) = .l (R.rev (w.ds (i-1))) := by
    rw [w.node3 (by omega)]; congr 3; omega
  constructor
  · rintro ⟨t,rfl⟩ z hz
    obtain ⟨k,hk,hsub⟩ := A.support t
    apply Finsupp.notMem_support_iff.1
    intro hzs
    have hvs := hsub hv
    have hzs' := hsub hzs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hvs hzs' hz
    push Not at hz
    rcases hvs with h|h
    · have := node_at_vtx hs hir.le hk.le h.symm
      subst this
      rcases hzs' with h'|h'
      · exact hz.1 (h'.trans n0)
      · exact hz.2.2 (h'.trans n1)
    · have := node_at_vtx hs hir.le hk h.symm
      have hk' : k = 4*i-1 := by omega
      subst hk'
      rcases hzs' with h'|h'
      · exact hz.2.1 (h'.trans n3)
      · rw [show 4*i-1+1 = 4*i by omega] at h'
        exact hz.1 (h'.trans n0)
  · intro hsupp
    set La : Pt := .l (R.rev (w.ds (i-1)))
    set Lb : Pt := .l (w.ds i)
    set vv : Pt := .vertex (w.vtx i)
    have hab : La ≠ Lb := by
      simp only [La,Lb,ne_eq,RibbonData.Point.l.injEq]; exact rev_ne_next hs hi0 hir
    have hva : vv ≠ La := by simp [vv,La]
    have hvb : vv ≠ Lb := by simp [vv,Lb]
    have hnn := fun z => Realization.nonneg _ u.val z
    have hle := fun z => Realization.le_one _ u.val z
    -- at most one of the two ports carries weight
    have hone : u.val.val La = 0 ∨ u.val.val Lb = 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨d,-,hT|hT⟩ := face_at_vertex R u.prop hv
      all_goals
        have ha := hT (Finsupp.mem_support_iff.2 hh.1)
        have hb := hT (Finsupp.mem_support_iff.2 hh.2)
        simp only [Finset.mem_insert,Finset.mem_singleton,La,Lb,reduceCtorEq,false_or,
          or_false,RibbonData.Point.l.injEq] at ha hb
        exact hab (by simp only [La,Lb]; rw [ha,hb])
    have hsub : ∀ z, u.val.val z ≠ 0 → z = vv ∨ z = La ∨ z = Lb := by
      intro z hz
      by_contra hh
      simp only [not_or] at hh
      exact hz (hsupp z (by simp [vv,La,Lb,hh.1,hh.2.1,hh.2.2]))
    rcases hone with ha|hb
    · -- the point lies on the segment from `v` to `L (ds i)`
      have hs2 : u.val.val.support ⊆ {vv,Lb} := by
        intro z hz
        rcases hsub z (Finsupp.mem_support_iff.1 hz) with h|h|h
        · simp [h]
        · exact absurd (h ▸ ha) (Finsupp.mem_support_iff.1 hz)
        · simp [h]
      have hsum := sum_two R.surface u hvb hs2
      let θ := u.val.val Lb
      have ht : ((4*i:Nat):ℝ) + θ ∈ Icc (0:ℝ) ((4*w.r:Nat):ℝ) := by
        have := hle Lb
        constructor
        · have := hnn Lb; positivity
        · push_cast
          have : (i:ℝ)+1 ≤ w.r := by exact_mod_cast hir
          linarith
      refine ⟨⟨_,ht⟩,?_⟩
      apply (coord_closedEmbedding R.surface).injective
      rw [A.coordEq]
      rw [arcCoord_affine w.nodeF (w.nodeF_injective hs) (k := 4*i) (by omega)
        (by constructor <;> push_cast <;> linarith [hnn Lb,hle Lb])]
      funext z
      simp only [basisAt,w.vertexAt_nodeF (by omega : 4*i ≤ 4*w.r),
        w.vertexAt_nodeF (by omega : 4*i+1 ≤ 4*w.r),n0,n1,Pi.add_apply,Pi.smul_apply,
        Pi.sub_apply,smul_eq_mul]
      change _ = u.val.val z
      by_cases hz1 : z = vv
      · subst hz1; simp [hvb]; linarith
      by_cases hz2 : z = Lb
      · subst hz2; simp [hvb.symm]; ring
      have : u.val.val z = 0 := by
        by_contra hh; rcases hsub z hh with h|h|h
        · exact hz1 h
        · exact hh (h ▸ ha)
        · exact hz2 h
      simp [hz1,hz2,this]
    · -- the point lies on the segment from `L (rev (ds (i-1)))` to `v`
      have hs2 : u.val.val.support ⊆ {vv,La} := by
        intro z hz
        rcases hsub z (Finsupp.mem_support_iff.1 hz) with h|h|h
        · simp [h]
        · simp [h]
        · exact absurd (h ▸ hb) (Finsupp.mem_support_iff.1 hz)
      have hsum := sum_two R.surface u hva hs2
      let θ := u.val.val La
      have ht : ((4*i:Nat):ℝ) - θ ∈ Icc (0:ℝ) ((4*w.r:Nat):ℝ) := by
        have := hle La
        have := hnn La
        have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi0
        constructor
        · push_cast; linarith
        · push_cast
          have : (i:ℝ) ≤ w.r := by exact_mod_cast hir.le
          linarith
      refine ⟨⟨_,ht⟩,?_⟩
      apply (coord_closedEmbedding R.surface).injective
      rw [A.coordEq]
      have hk : 4*i-1 < 4*w.r := by omega
      have hcast : ((4*i-1:Nat):ℝ) = 4*(i:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hIcc : ((4*i:Nat):ℝ) - θ ∈ Icc ((4*i-1:Nat):ℝ) ((4*i-1+1:Nat):ℝ) := by
        rw [show 4*i-1+1 = 4*i by omega,hcast]
        push_cast
        constructor <;> linarith [hnn La,hle La]
      rw [arcCoord_affine w.nodeF (w.nodeF_injective hs) (k := 4*i-1) hk hIcc]
      funext z
      simp only [basisAt,w.vertexAt_nodeF (by omega : 4*i-1 ≤ 4*w.r),
        show 4*i-1+1 = 4*i by omega,w.vertexAt_nodeF (by omega : 4*i ≤ 4*w.r),n0,n3,
        Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hcast]
      change _ = u.val.val z
      by_cases hz1 : z = vv
      · subst hz1; simp [hva]; linarith
      by_cases hz2 : z = La
      · subst hz2; simp [hva.symm]; ring
      have : u.val.val z = 0 := by
        by_contra hh; rcases hsub z hh with h|h|h
        · exact hz1 h
        · exact hz2 h
        · exact hh (h ▸ hb)
      simp [hz1,hz2,this]

/-- **Transversal crossing at a vertex of degree four.** If two simple walks pass through a
vertex of degree four using alternating ports, their PL arcs cross transversally at the vertex
centre. -/
theorem transversal_at_deg4 {x₀ : V} (S : Deg4 R x₀) {w w' : DartWalk R} (A : WalkArcPL R w)
    (A' : WalkArcPL R w') (hs : w.Simple) (hs' : w'.Simple) {i j : Nat} (hi0 : 0 < i)
    (hir : i < w.r) (hj0 : 0 < j) (hjr : j < w'.r) (hx : w.vtx i = x₀) (hx' : w'.vtx j = x₀)
    (h02 : ({.l (R.rev (w.ds (i-1))),.l (w.ds i)} : Finset Pt) = {S.lP 0,S.lP 2})
    (h13 : ({.l (R.rev (w'.ds (j-1))),.l (w'.ds j)} : Finset Pt) = {S.lP 1,S.lP 3}) :
    TransversalAt (range A.g) (range A'.g) (vertexSite R x₀) := by
  refine ⟨S.openStar,S.isOpen_openStar,S.site_mem,S.chart,S.chart_site,?_,?_⟩
  · intro u
    have hu : 0 < u.val.val.val (.vertex (w.vtx i)) := by
      have := u.prop; rw [hx,← S.vP_eq]; exact this
    rw [A.mem_range_iff hs hi0 hir u.val hu,← S.trace_horizontal]
    have hset : ({.vertex (w.vtx i),.l (R.rev (w.ds (i-1))),.l (w.ds i)} : Finset Pt) =
        {S.vP,S.lP 0,S.lP 2} := by
      rw [Finset.insert_eq,h02,hx,← S.vP_eq,← Finset.insert_eq]
    rw [hset]
  · intro u
    have hu : 0 < u.val.val.val (.vertex (w'.vtx j)) := by
      have := u.prop; rw [hx',← S.vP_eq]; exact this
    rw [A'.mem_range_iff hs' hj0 hjr u.val hu,← S.trace_vertical]
    have hset : ({.vertex (w'.vtx j),.l (R.rev (w'.ds (j-1))),.l (w'.ds j)} : Finset Pt) =
        {S.vP,S.lP 1,S.lP 3} := by
      rw [Finset.insert_eq,h13,hx',← S.vP_eq,← Finset.insert_eq]
    rw [hset]

end Generic

end HananiTutteGenusThree.Upper

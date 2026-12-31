import RandomThresholds.PruningAlternativeSelector
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Elementary local-to-global shortening in a thin connected graph.
Take a loop vertex farthest from the initial point. A locally geodesic
segment centered there would force a strictly farther vertex by
thinness of its triangle with the basepoint. This directly supplies a
short nongeodesic subwalk without any external hyperbolicity theorem. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open SimpleGraph
variable {W : Type*} (G : SimpleGraph W)

theorem geodesic_split_at (hc : G.Connected) {u v : W} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (j : ℕ) (hj : j ≤ p.length) :
    G.dist u (p.getVert j) = j ∧ G.dist (p.getVert j) v = p.length-j := by
  have h₁ := G.dist_le (p.take j)
  have h₂ := G.dist_le (p.drop j)
  rw [Walk.take_length,Nat.min_eq_left hj] at h₁
  rw [Walk.drop_length] at h₂
  have h₃ := hc.dist_triangle (u := u) (v := p.getVert j) (w := v)
  omega

theorem geodesic_dist_add_of_support (hc : G.Connected) {u v z : W}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (hz : z ∈ p.support) :
    G.dist u z + G.dist z v = G.dist u v := by
  obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have h := geodesic_split_at G hc p hp j hj'
  rw [hj] at h
  omega

/-- Any closed walk of length at least 2s in a graph with δ-thin
geodesic triangles, where s>2δ, has a *linear*, not merely cyclic,
subsegment of length 2s whose endpoints are strictly closer. -/
theorem closed_walk_short_segment (hc : G.Connected) (δ s : ℕ) (hs : 2*δ < s)
    (hthin : ∀ {u v z : W} (p : G.Walk u v), p.length = G.dist u v →
      ∀ (q : G.Walk u z) (r : G.Walk z v) {a : W}, a ∈ p.support →
        ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ G.dist a b ≤ δ)
    {root : W} (w : G.Walk root root) (hw : 2*s ≤ w.length) :
    ∃ i : ℕ, i+2*s ≤ w.length ∧ G.dist (w.getVert i) (w.getVert (i+2*s)) < 2*s := by
  classical
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image w.support.toFinset (G.dist root)
    ⟨root,List.mem_toFinset.mpr w.start_mem_support⟩
  have hmax' (a : W) (ha : a ∈ w.support) : G.dist root a ≤ G.dist root b :=
    hmax a (List.mem_toFinset.mpr ha)
  by_cases hsmall : G.dist root b < s
  · refine ⟨0,by simpa using hw,?_⟩
    rw [Walk.getVert_zero]
    have h := hmax' (w.getVert (0+2*s)) (w.getVert_mem_support _)
    omega
  · obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hb)
    have h₁ := G.dist_le (w.take j)
    rw [Walk.take_length,Nat.min_eq_left hj',hj] at h₁
    have h₂ := G.dist_le (w.drop j)
    rw [Walk.drop_length,hj,G.dist_comm] at h₂
    have hjlo : s ≤ j := by omega
    have hjhi : j+s ≤ w.length := by omega
    let i := j-s
    have hib : i+s = j := by dsimp [i]; omega
    have hi : i+2*s ≤ w.length := by omega
    let c := w.getVert i
    let d := w.getVert (i+2*s)
    let p := (w.drop i).take (2*s)
    have hl : p.length = 2*s := by
      simp [p,Nat.min_eq_left (show 2*s ≤ w.length-i by omega)]
    have hmid : p.getVert s = b := by
      simp only [p,Walk.take_getVert,Walk.drop_getVert]
      rw [Nat.min_eq_right (by omega),hib,hj]
    by_cases hshort : G.dist c d < 2*s
    · exact ⟨i,hi,hshort⟩
    · have hp : p.length = G.dist c d := by
        have h := G.dist_le p
        change G.dist c ((w.drop i).getVert (2*s)) ≤ p.length at h
        rw [hl,Walk.drop_getVert] at h
        change G.dist c d ≤ 2*s at h
        omega
      have hp' : p.length = G.dist (w.getVert i) ((w.drop i).getVert (2*s)) := by
        rw [hl,Walk.drop_getVert]
        rw [hl] at hp
        exact hp
      obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist c root
      obtain ⟨r,hr⟩ := hc.exists_walk_length_eq_dist root d
      let r' := r.copy rfl (show d = (w.drop i).getVert (2*s) by simp [d])
      have hr' : r'.length = G.dist root ((w.drop i).getVert (2*s)) := by
        simp [r',hr,d]
      have hb' : b ∈ p.support := hmid ▸ p.getVert_mem_support s
      obtain ⟨t,ht,hbt⟩ := hthin p hp' q r' hb'
      have hsplit := geodesic_split_at G hc p hp' s (by omega)
      rw [hmid] at hsplit
      have hbc : G.dist c b = s := hsplit.1
      have hbd : G.dist b d = s := by
        have H := hsplit.2
        rw [hl,Walk.drop_getVert] at H
        exact H.trans (by omega)
      have hmaxc := hmax' c (w.getVert_mem_support i)
      have hmaxd := hmax' d (w.getVert_mem_support (i+2*s))
      have hroot := hc.dist_triangle (u := root) (v := t) (w := b)
      rw [G.dist_comm (u := t) (v := b)] at hroot
      rcases ht with ht|ht
      · have hqsplit := geodesic_dist_add_of_support G hc q hq ht
        have hcb := hc.dist_triangle (u := c) (v := t) (w := b)
        rw [G.dist_comm (u := t) (v := root),G.dist_comm (u := c) (v := root)] at hqsplit
        rw [G.dist_comm (u := t) (v := b)] at hcb
        omega
      · have hrsplit := geodesic_dist_add_of_support G hc r' hr' ht
        rw [Walk.drop_getVert] at hrsplit
        change G.dist root t + G.dist t d = G.dist root d at hrsplit
        have hbd' := hc.dist_triangle (u := b) (v := t) (w := d)
        omega

/-- The actual lift admits a short replacement for every sufficiently
long loop, with a shorter walk between the exact endpoints. -/
theorem ThinVoltageCertificate.shortening
    {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
    (X : TriComplex V E F) {S : FaceState X.incident} {m : ℕ}
    (Q : ThinVoltageCertificate X S m) {root : Q.G × V}
    (w : (Q.voltage.graph X).Walk root root)
    (hw : 2*(6*m+1) ≤ w.length) :
    ∃ i : ℕ, i+2*(6*m+1) ≤ w.length ∧
      ∃ q : (Q.voltage.graph X).Walk (w.getVert i) (w.getVert (i+2*(6*m+1))),
        q.length < 2*(6*m+1) := by
  have hc := Q.isTree.connected.mono Q.tree_le
  obtain ⟨i,hi,hshort⟩ := closed_walk_short_segment _ hc (3*m) (6*m+1) (by omega)
    (fun {_ _ _} p hp q r {_} ha => Q.thin X p hp q r ha) w hw
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist _ _
  exact ⟨i,hi,q,hq.symm ▸ hshort⟩

#print axioms closed_walk_short_segment
#print axioms ThinVoltageCertificate.shortening
end RandomThresholds.Pruning

module

public import TopComb.BorelDiagonal.Gram.Pairing

@[expose] public section

/-!
# Face pullbacks of periodic diagonal data

* `K33.periodic_parity`: an explicit mod-`2` linear identity for periodic diagonal data on the
  complete bipartite graph `K₃,₃` (`K33Faces`).
* `FaceMapData S T a`: a map from the faces of `S` to chains on `T` that commutes with the
  boundary, sends disjoint faces to chains with disjoint supports and vertices to vertices; only
  the faces of `S` are mapped, which permits graphs as domains.
* `facePullback_diagonal`: periodic diagonal data pull back along such maps.
* `diagonalData_restrict`: periodic diagonal data restrict along injective simplicial vertex
  maps.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal
noncomputable section
open Finset
open scoped Classical
/-- The faces of the complete bipartite graph `K₃,₃` on `{0, 1, 2}` and `{3, 4, 5}`, with the
empty face. -/
def K33Faces : Finset (Finset (Fin 6)) :=
  {∅,{0},{1},{2},{3},{4},{5},{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}}

namespace K33
/-- Exact mod-two linear certificate for the K3,3 periodic diagonal. -/
theorem periodic_parity (u : ℕ→Cochain (Fin 6)) (h : DiagonalData (↑K33Faces) u 2) :
    u 0 ({0,3} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({0,5} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({2,5} : Finset (Fin 6)) +
    u 0 ({0,4} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({0,4} : Finset (Fin 6)) ({0,5} : Finset (Fin 6)) +
    u 0 ({0,4} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({0,4} : Finset (Fin 6)) ({2,5} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({0,5} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({2,5} : Finset (Fin 6)) +
    u 0 ({1,4} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({1,4} : Finset (Fin 6)) ({0,5} : Finset (Fin 6)) +
    u 0 ({1,4} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({1,4} : Finset (Fin 6)) ({2,5} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({0,4} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({0,3} : Finset (Fin 6)) ({2,4} : Finset (Fin 6)) +
    u 0 ({0,5} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({0,5} : Finset (Fin 6)) ({0,4} : Finset (Fin 6)) +
    u 0 ({0,5} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({0,5} : Finset (Fin 6)) ({2,4} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({0,4} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({1,3} : Finset (Fin 6)) ({2,4} : Finset (Fin 6)) +
    u 0 ({1,5} : Finset (Fin 6)) ({0,3} : Finset (Fin 6)) +
    u 0 ({1,5} : Finset (Fin 6)) ({0,4} : Finset (Fin 6)) +
    u 0 ({1,5} : Finset (Fin 6)) ({2,3} : Finset (Fin 6)) +
    u 0 ({1,5} : Finset (Fin 6)) ({2,4} : Finset (Fin 6)) = 1 := by
  have h0 := h.2.2.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({0,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h0
  have h1 := h.2.2.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h1
  have h2 := h.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({1,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h3 := h.2.2.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h3
  have h4 := h.2.2.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({2,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h4
  have h5 := h.1 0 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({2,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h6 := h.1 0 (by decide) ({0,4} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h7 := h.1 0 (by decide) ({0,4} : Finset (Fin 6)) (by decide) ({1,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h8 := h.1 0 (by decide) ({0,4} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h9 := h.1 0 (by decide) ({0,4} : Finset (Fin 6)) (by decide) ({2,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h10 := h.2.2.1 0 (by decide) ({0,5} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h10
  have h11 := h.2.2.1 0 (by decide) ({0,5} : Finset (Fin 6)) (by decide) ({0,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h11
  have h12 := h.2.2.1 0 (by decide) ({0,5} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h12
  have h13 := h.2.2.1 0 (by decide) ({0,5} : Finset (Fin 6)) (by decide) ({2,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h13
  have h14 := h.2.2.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h14
  have h15 := h.2.2.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({0,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h15
  have h16 := h.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({0,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h17 := h.2.2.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h17
  have h18 := h.2.2.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({2,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h18
  have h19 := h.1 0 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({2,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h20 := h.1 0 (by decide) ({1,4} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h21 := h.1 0 (by decide) ({1,4} : Finset (Fin 6)) (by decide) ({0,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h22 := h.1 0 (by decide) ({1,4} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h23 := h.1 0 (by decide) ({1,4} : Finset (Fin 6)) (by decide) ({2,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h24 := h.2.2.1 0 (by decide) ({1,5} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h24
  have h25 := h.2.2.1 0 (by decide) ({1,5} : Finset (Fin 6)) (by decide) ({0,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h25
  have h26 := h.2.2.1 0 (by decide) ({1,5} : Finset (Fin 6)) (by decide) ({2,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h26
  have h27 := h.2.2.1 0 (by decide) ({1,5} : Finset (Fin 6)) (by decide) ({2,4} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h27
  have h28 := h.2.2.1 0 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h28
  have h29 := h.1 0 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({0,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h30 := h.2.2.1 0 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6))
      (by decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h30
  have h31 := h.1 0 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({1,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h32 := h.1 0 (by decide) ({2,4} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h33 := h.1 0 (by decide) ({2,4} : Finset (Fin 6)) (by decide) ({0,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h34 := h.1 0 (by decide) ({2,4} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h35 := h.1 0 (by decide) ({2,4} : Finset (Fin 6)) (by decide) ({1,5} : Finset (Fin 6)) (by
      decide) (by decide)
  have h36 := h.2.2.1 1 (by decide) ({0} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6)) (by
      decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h36
  have h37 := h.1 1 (by decide) ({1,3} : Finset (Fin 6)) (by decide) ({0} : Finset (Fin 6)) (by
      decide) (by decide)
  have h38 := h.2.2.1 1 (by decide) ({0} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6)) (by
      decide)
  norm_num [delta,BorelDiagonal.norm,Finset.sum_insert,Finset.sum_singleton,
    Finset.erase_insert_of_ne] at h38
  have h39 := h.1 1 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({0} : Finset (Fin 6)) (by
      decide) (by decide)
  have h40 := h.1 1 (by decide) ({0,3} : Finset (Fin 6)) (by decide) ({1} : Finset (Fin 6)) (by
      decide) (by decide)
  have h41 := h.1 1 (by decide) ({2,3} : Finset (Fin 6)) (by decide) ({1} : Finset (Fin 6)) (by
      decide) (by decide)
  have h42 := h.1 1 (by decide) ({2} : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h43 := h.1 1 (by decide) ({2} : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h44 := h.2.2.2 0 (by decide)
  have h45 := h.1 2 (by decide) ({0} : Finset (Fin 6)) (by decide) ({1} : Finset (Fin 6)) (by
      decide) (by decide)
  have h46 := h.1 2 (by decide) (∅ : Finset (Fin 6)) (by decide) ({0,3} : Finset (Fin 6)) (by
      decide) (by decide)
  have h47 := h.1 2 (by decide) (∅ : Finset (Fin 6)) (by decide) ({1,3} : Finset (Fin 6)) (by
      decide) (by decide)
  linear_combination (norm := ring_nf) h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 + h11
      + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 + h20 + h21 + h22 + h23 + h24 + h25 + h26
          + h27 + h28 + h29 + h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39 + h40 + h41
              + h42 + h43 + h44 + h45 + h46 + h47
  have htwo : (2:F)=0 := by decide
  have hfour : (4:F)=0 := by decide
  simp [htwo,hfour]
end K33

end
end TopComb.BorelDiagonal

namespace TopComb.BorelDiagonal
noncomputable section
open Finset
open Gram
open scoped Classical BigOperators
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Unlike the full simplex chain-map interface, only actual source faces
are required. This permits 1-dimensional graph domains in surfaces. -/
structure FaceMapData (S : Set (Finset V)) (T : Set (Finset W))
    (a : Finset V→Chains W) : Prop where
  support : ∀ s∈S, ∀ t∈(a s).support,t∈T
  boundary : ∀ s∈S, chainBd (a s)=∑ x∈s,a (s.erase x)
  separate : ∀ s∈S,∀ t∈S,Disjoint s t→
    ∀ x∈(a s).support,∀ y∈(a t).support,Disjoint x y
  vertex : ∀ v, {v}∈S→∃ w, {w}∈T ∧ a {v}=e {w}

/-- The pullback of a cochain along a map `a` from faces to chains: `(s, t) ↦ f(a s, a t)`. -/
def facePullback (a : Finset V→Chains W) (f : Cochain W) : Cochain V :=
  fun s t => linEval f (a s) (a t)

theorem facePullback_delta {S : Set (Finset V)} {T : Set (Finset W)}
    {a : Finset V→Chains W} (ha : FaceMapData S T a) (f : Cochain W)
    (s : Finset V) (hs : s∈S) (t : Finset V) (ht : t∈S) :
    delta (facePullback a f) s t = facePullback a (delta f) s t := by
  change (∑ x∈s,linEval f (a (s.erase x)) (a t)) + (∑ y∈t,linEval f (a s) (a (t.erase y))) =
    linEval (delta f) (a s) (a t)
  rw [linEval_delta,ha.boundary s hs,ha.boundary t ht,map_sum,map_sum,LinearMap.sum_apply]

theorem facePullback_diagonal {S : Set (Finset V)} {T : Set (Finset W)}
    {a : Finset V→Chains W} (ha : FaceMapData S T a)
    {u : ℕ→Cochain W} (h : DiagonalData T u 2) :
    DiagonalData S (fun i=>facePullback a (u i)) 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi s hs t ht hd
    unfold facePullback
    apply linEval_zero_of
    intro x hx y hy
    exact h.1 i hi _ (ha.support s hs x hx) _ (ha.support t ht y hy)
      (ha.separate s hs t ht hd x hx y hy)
  · intro s hs t ht
    rw [facePullback_delta ha _ _ hs _ ht]
    unfold facePullback
    exact linEval_zero_of _ _ _ (fun x hx y hy=>h.2.1 _ (ha.support s hs x hx)
      _ (ha.support t ht y hy))
  · intro i hi s hs t ht
    rw [facePullback_delta ha _ _ hs _ ht]
    unfold facePullback BorelDiagonal.norm
    have he := eval_on_eq T (h.2.2.1 i hi) (a s) (a t)
      (ha.support s hs) (ha.support t ht)
    simpa [linEval_norm] using he
  · intro v hv
    obtain ⟨w,hw,he⟩ := ha.vertex v hv
    simpa [facePullback,he] using h.2.2.2 w hw

end
end TopComb.BorelDiagonal

namespace TopComb.BorelDiagonal
noncomputable section
open Finset
open scoped Classical BigOperators
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Restriction of periodic diagonal data along an injective simplicial
vertex map; the source and target are arbitrary actual face sets. -/
theorem diagonalData_restrict {S : Set (Finset V)} {T : Set (Finset W)}
    (f : V↪W) (hface : ∀ s∈S,s.map f∈T)
    {u : ℕ→Cochain W} (h : DiagonalData T u 2) :
    DiagonalData S (fun i s t=>u i (s.map f) (t.map f)) 2 := by
  have hδ (v : Cochain W) (s t : Finset V) :
      delta (fun s t=>v (s.map f) (t.map f)) s t=delta v (s.map f) (t.map f) := by
    change (∑ x∈s, v ((s.erase x).map f) (t.map f)) +
      (∑ y∈t, v (s.map f) ((t.erase y).map f)) =
      (∑ x∈s.map f,v ((s.map f).erase x) (t.map f)) +
      (∑ y∈t.map f,v (s.map f) ((t.map f).erase y))
    rw [Finset.sum_map,Finset.sum_map]
    simp only [Finset.map_erase]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi s hs t ht hd
    exact h.1 i hi _ (hface s hs) _ (hface t ht) (by simpa using hd)
  · intro s hs t ht
    rw [hδ]
    exact h.2.1 _ (hface s hs) _ (hface t ht)
  · intro i hi s hs t ht
    rw [hδ]
    exact h.2.2.1 i hi _ (hface s hs) _ (hface t ht)
  · intro v hv
    have hf := hface {v} hv
    simp only [Finset.map_singleton] at hf ⊢
    exact h.2.2.2 (f v) hf

end
end TopComb.BorelDiagonal

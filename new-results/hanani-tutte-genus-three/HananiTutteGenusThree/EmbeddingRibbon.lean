import HananiTutteGenusThree.CorollaryRotationGenus
import HananiTutteGenusThree.UpperCycles

/-!
# Rotation systems from a single rotation permutation

A *rotation* of a finite loopless multigraph (darts `D`, reversal `rev`, initial vertices
`vertex`, edges `edge`) is a permutation `next` of the darts that fixes the initial vertex of
every dart and permutes the darts at every vertex cyclically (`IsRotation`). If every vertex has
degree at least two, such a permutation determines a rotation system in the sense of
`RibbonData`, whose faces are the cycles of the face permutation `d ↦ next (rev d)`
(`ribbonOfRotation`). Its capped ribbon surface has Euler characteristic
`|V| - |E| + #faces` (`eulerChar_ribbonOfRotation`).

This is the last step of the planned proof of `EmbeddingRotationPrinciple`
(`EmbeddingReduction`): the topological part produces a rotation permutation with enough face
cycles, and `hasRotationOfGenusLEWith_of_rotation` turns it into
`HasRotationOfGenusLEWith`.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.Ribbon HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Grid HananiTutteGenusThree.Corollary HananiTutteGenusThree.Upper

set_option linter.unusedSectionVars false

variable {D V E : Type} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]

/-- `next` is a rotation for the initial vertices `vertex`: it fixes the initial vertex of every
dart, and any two darts at the same vertex lie in one cycle of `next`. -/
structure IsRotation (next : Perm D) (vertex : D → V) : Prop where
  vertex_next : ∀ d, vertex (next d) = vertex d
  sameCycle : ∀ a b, vertex a = vertex b → next.SameCycle a b

/-- The face permutation `d ↦ next (rev d)`. -/
abbrev facePerm (rev next : Perm D) : Perm D := rev.trans next

theorem facePerm_apply (rev next : Perm D) (d : D) : facePerm rev next d = next (rev d) := rfl

/-- A point moved by neither a permutation nor any other point of its cycle: if a permutation
fixes `b`, then `b` is the only point of its cycle. -/
theorem eq_of_sameCycle_of_fixed {p : Perm D} {b d : D} (hb : p b = b) (h : p.SameCycle b d) :
    d = b := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← hi]
  exact pow_apply_eq_self_of_apply_eq_self hb i

/-- The hypotheses under which a rotation permutation gives a rotation system. -/
structure RotationHyp (rev next : Perm D) (vertex : D → V) (edge : D → E) : Prop where
  rev_rev : ∀ d, rev (rev d) = d
  vertex_rev_ne : ∀ d, vertex (rev d) ≠ vertex d
  edge_fibre : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d
  edge_surj : Function.Surjective edge
  degree : ∀ v, 2 ≤ Fintype.card {d // vertex d = v}
  rotation : IsRotation next vertex

namespace RotationHyp

variable {rev next : Perm D} {vertex : D → V} {edge : D → E}

theorem exists_dart (h : RotationHyp rev next vertex edge) (v : V) : ∃ b, vertex b = v := by
  have h2 := h.degree v
  have : Nonempty {d // vertex d = v} := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨⟨b, hb⟩⟩ := this
  exact ⟨b, hb⟩

theorem next_ne (h : RotationHyp rev next vertex edge) (b : D) : next b ≠ b := by
  intro hb
  have h2 := h.degree (vertex b)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ :=
    (Fintype.one_lt_card_iff (α := {d // vertex d = vertex b})).1 (by omega)
  have ex := eq_of_sameCycle_of_fixed hb (h.rotation.sameCycle b x hx.symm)
  have ey := eq_of_sameCycle_of_fixed hb (h.rotation.sameCycle b y hy.symm)
  exact hxy (Subtype.ext (ex.trans ey.symm))

theorem facePerm_ne (h : RotationHyp rev next vertex edge) (b : D) : facePerm rev next b ≠ b := by
  intro hb
  apply h.vertex_rev_ne b
  rw [← h.rotation.vertex_next (rev b)]
  exact congrArg vertex hb

end RotationHyp

/-- The face labels of a rotation: the cycles of the face permutation. -/
abbrev RotFace (rev next : Perm D) : Type := Cycles (facePerm rev next)

noncomputable instance (rev next : Perm D) : Fintype (RotFace rev next) := Fintype.ofFinite _

noncomputable instance (rev next : Perm D) : DecidableEq (RotFace rev next) :=
  Classical.decEq _

/-- **The rotation system of a rotation permutation**, with the face cycles as faces. -/
noncomputable def ribbonOfRotation {rev next : Perm D} {vertex : D → V} {edge : D → E}
    (h : RotationHyp rev next vertex edge) : RibbonData D V E (RotFace rev next) where
  next := next
  rev := rev
  vertex := vertex
  edge := edge
  face := label (facePerm rev next)
  rev_rev := h.rev_rev
  vertex_next := h.rotation.vertex_next
  vertex_rev_ne := h.vertex_rev_ne
  edge_fibre := h.edge_fibre
  edge_surj := h.edge_surj
  face_next_rev := fun d => label_apply (facePerm rev next) d
  vertex_cycle := fun v =>
    cycleCoordinatesOfSameCycle next vertex v (Classical.choose (h.exists_dart v))
      (Classical.choose_spec (h.exists_dart v)) (h.next_ne _) h.rotation.vertex_next
      (fun d hd => h.rotation.sameCycle _ d
        ((Classical.choose_spec (h.exists_dart v)).trans hd.symm))
  face_cycle := fun f =>
    cycleCoordinatesOfSameCycle (facePerm rev next) (label (facePerm rev next)) f f.out
      (Quotient.out_eq f) (h.facePerm_ne _) (label_apply (facePerm rev next))
      (fun _ hd => (label_eq_iff _ _ _).1 ((Quotient.out_eq f).trans hd.symm))

section Count

variable [Fintype V] [Fintype E]

/-- Each edge has exactly two darts. -/
theorem card_darts_eq_two_mul {rev : D → D} {vertex : D → V} {edge : D → E}
    (hloop : ∀ d, vertex (rev d) ≠ vertex d) (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) : Fintype.card D = 2 * Fintype.card E := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := edge) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfibre : ∀ e, (Finset.univ.filter fun d => edge d = e).card = 2 := by
    intro e
    obtain ⟨d, rfl⟩ := hsurj e
    have hs : (Finset.univ.filter fun a => edge a = edge d) = {d, rev d} := by
      ext a
      simp [hfib d a]
    rw [hs, Finset.card_pair]
    exact fun hd => hloop d (by rw [← hd])
  simp only [hfibre, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- The number of faces of the rotation. -/
noncomputable def faceCount (rev next : Perm D) : ℕ := cycleCard (facePerm rev next)

/-- **The Euler characteristic of the rotation system of a rotation**:
`|V| - |E| + #faces`. -/
theorem eulerChar_ribbonOfRotation {rev next : Perm D} {vertex : D → V} {edge : D → E}
    (h : RotationHyp rev next vertex edge) :
    (ribbonOfRotation h).surface.eulerChar =
      (Fintype.card V : ℤ) - Fintype.card E + faceCount rev next := by
  rw [RibbonData.eulerChar_ribbon]
  have hD := card_darts_eq_two_mul (rev := rev) h.vertex_rev_ne h.edge_fibre h.edge_surj
  have hF : Fintype.card (RotFace rev next) = faceCount rev next := by
    rw [faceCount, cycleCard, Nat.card_eq_fintype_card]
  rw [hF, hD]
  push_cast
  ring

/-- **From a rotation with enough faces to `HasRotationOfGenusLEWith`.** Let `next` be a rotation
of a finite loopless multigraph of minimum degree at least two. If
`2c - 2g ≤ |V| - |E| + #faces`, then the graph has a rotation system of genus at most `g` with
`c` components in the sense of `HasRotationOfGenusLEWith`. -/
theorem hasRotationOfGenusLEWith_of_rotation {rev : D → D} {vertex : D → V} {edge : D → E}
    (hrr : ∀ d, rev (rev d) = d) (hloop : ∀ d, vertex (rev d) ≠ vertex d)
    (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d) (hsurj : Function.Surjective edge)
    (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v}) (next : Perm D)
    (hrot : IsRotation next vertex) (c g : ℕ)
    (hχ : 2 * (c : ℤ) - 2 * g ≤
      (Fintype.card V : ℤ) - Fintype.card E + faceCount (Function.Involutive.toPerm rev hrr) next) :
    HasRotationOfGenusLEWith c D V E rev vertex edge g := by
  have h : RotationHyp (Function.Involutive.toPerm rev hrr) next vertex edge :=
    ⟨hrr, hloop, hfib, hsurj, hdeg, hrot⟩
  refine ⟨RotFace (Function.Involutive.toPerm rev hrr) next, inferInstance, inferInstance,
    ribbonOfRotation h, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [eulerChar_ribbonOfRotation h]
  exact hχ

end Count

end HananiTutteGenusThree.Embedding

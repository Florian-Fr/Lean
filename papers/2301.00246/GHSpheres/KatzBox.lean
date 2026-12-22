module

public import GHSpheres.KatzReplacement
public import GHSpheres.KatzShape

@[expose] public section

/-!
# Compatible families of labelled tetrahedra

Each column in a family of labelled tetrahedra is a cluster. A transversal
chooses one entry from each column. Any two such choices vary by replacing
one entry at a time. Each replacement can be made continuously, preserving
compatibility with the entire family.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 4

variable {α : Type*} {q : ℝ}

/-- Vertices within a column all belong to the same cluster. -/
structure Box (q : ℝ) (v : α → I → E) : Prop where
  shape : ∀ a, Shape q (v a)
  dot : ∀ a b i j, -q < ⟪v a i, v b j⟫
  close : ∀ a b i, Close (v a i) (v b i)

namespace Box

/-- A transversal of the four columns. -/
def pick (v : α → I → E) (w : I → α) (i : I) : E := v (w i) i

variable [Fintype α]

private def allPoints (v : α → I → E) := univ.image (fun p : α × I => v p.1 p.2)

abbrev Other (i : I) := {j : I // j ≠ i}

/-- The three columns complementary to column `i`. -/
def other (v : α → I → E) (i : I) :=
  univ.image (fun p : α × Other i => v p.1 p.2.val)

/-- Triangles choosing one vertex each from the three complementary columns. -/
def triangles (v : α → I → E) (i : I) :=
  univ.image (fun w : I → α => (univ.erase i).image (pick v w))

variable {v : α → I → E} (h : Box q v) (hb : q < cutoff)

private theorem in_all (v : α → I → E) (a : α) (i : I) : v a i ∈ allPoints v :=
  mem_image.mpr ⟨(a, i), mem_univ _, rfl⟩

private theorem in_other (v : α → I → E) (a : α) {i j : I} (h : j ≠ i) :
    v a j ∈ other v i := mem_image.mpr ⟨(a, ⟨j, h⟩), mem_univ _, rfl⟩

private theorem split_image (f : I → E) (i : I) :
    univ.image f = insert (f i) ((univ.erase i).image f) := by
  exact (congrArg (image f) (insert_erase (mem_univ i))).symm.trans (image_insert ..)

omit [Fintype α] in
private theorem pick_image (f : I → α) (a : α) (i : I) :
    univ.image (pick v (Function.update f i a)) =
      insert (v a i) ((univ.erase i).image (pick v f)) := by
  rw [split_image _ i]
  have hh : pick v (Function.update f i a) i = v a i := by simp [pick]
  rw [hh]
  congr 1
  apply image_congr
  intro j hj
  simp [pick, Function.update_of_ne (mem_erase.mp hj).1]

include h hb

private theorem all_small : Small (allPoints v) := by
  constructor
  · intro x hx
    obtain ⟨p, -, rfl⟩ := mem_image.mp hx
    exact (h.shape p.1).1 _
  intro x hx y hy
  obtain ⟨p, -, rfl⟩ := mem_image.mp hx
  obtain ⟨r, -, rfl⟩ := mem_image.mp hy
  exact (neg_lt_neg hb).trans (h.dot _ _ _ _)

theorem other_small (i : I) : Small (other v i) := by
  apply (h.all_small hb).of_subset
  intro x hx
  obtain ⟨p, -, rfl⟩ := mem_image.mp hx
  exact in_all _ _ _

private theorem choice_base (w : I → α) :
    Base (allPoints v) (univ.image (pick v w)) := by
  let a := w 0
  have he (s : Finset I) :
      Base (allPoints v) (univ.image (pick v (fun i => if i ∈ s then w i else a))) := by
    induction s using Finset.induction_on with
    | empty =>
      have h₀ := (h.shape a).base hb
      have hh : pick v (fun i => if i ∈ (∅ : Finset I) then w i else a) = v a := by
        ext i; simp [pick]
      rw [hh]
      exact ⟨image_subset_iff.mpr fun i _ => in_all _ _ _, h₀.card, h₀.zero⟩
    | @insert i s hn ih =>
      let f : I → α := fun i => if i ∈ s then w i else a
      have hfi : Function.Injective (pick v f) := by
        have hc : (univ.image (pick v f)).card = (univ : Finset I).card := by
          simpa using ih.card
        exact fun j k he => card_image_iff.mp hc (mem_univ j) (mem_univ k) he
      have hh : (fun j => if j ∈ insert i s then w j else a) = Function.update f i (w i) := by
        ext j
        by_cases e : j = i
        · subst j; simp
        simp [e, f]
      rw [hh, pick_image, image_erase hfi]
      exact base_replace (h.all_small hb) ih _ _ (mem_image_of_mem _ (mem_univ _))
        (in_all _ _ _) (h.close (f i) (w i) i)
  simpa using he univ

/-- Selecting a different row for each column gives a tetrahedron about zero. -/
theorem pick_shape (w : I → α) : Shape q (pick v w) := by
  refine ⟨fun i => (h.shape (w i)).1 i, fun i j => h.dot (w i) (w j) i j, ?_⟩
  simpa using (h.choice_base hb w).zero

theorem facets [Nonempty α] (i : I) : Facets (other v i) (triangles v i) := by
  have hsub (w : I → α) : (univ.erase i).image (pick v w) ⊆ other v i :=
    image_subset_iff.mpr fun _ hj => in_other _ _ (mem_erase.mp hj).1
  constructor
  · exact univ_nonempty.image _
  · intro T hT
    obtain ⟨w, -, rfl⟩ := mem_image.mp hT
    exact hsub w
  · intro T hT
    obtain ⟨w, -, rfl⟩ := mem_image.mp hT
    rw [card_image_of_injective _ ((h.pick_shape hb w).injective hb),
      card_erase_of_mem (mem_univ _)]
    simp
  intro T hT x hx
  obtain ⟨w, -, rfl⟩ := mem_image.mp hT
  obtain ⟨⟨a, j, hji⟩, -, rfl⟩ := mem_image.mp hx
  have hm : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ _⟩
  refine ⟨pick v w j, mem_image_of_mem _ hm, mem_image.mpr
    ⟨Function.update w j a, mem_univ _, ?_⟩⟩
  rw [← image_erase ((h.pick_shape hb w).injective hb)]
  have he := (congrArg (image (pick v (Function.update w j a)))
    (insert_erase hm)).symm.trans (image_insert ..)
  refine he.trans ?_
  rw [show pick v (Function.update w j a) j = v a j by simp [pick]]
  apply congrArg (insert (v a j))
  exact image_congr fun k hk => by simp [pick, Function.update_of_ne (mem_erase.mp hk).1]

/-- A member of the selected column is an admissible fourth vertex. -/
theorem in_region (i : I) (a : α) : v a i ∈ region q (other v i) (triangles v i) := by
  refine ⟨(h.shape a).1 _, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨b, j, -⟩, -, rfl⟩ := mem_image.mp hx
    exact h.dot _ _ _ _
  intro T hT
  obtain ⟨w, hw⟩ := mem_image.mp hT
  have : Nonempty α := ⟨a⟩
  have hsub := (h.facets hb i).sub _ hT
  obtain ⟨-, rfl⟩ := hw
  have he := h.choice_base hb (Function.update w i a)
  rw [pick_image] at he
  exact ⟨insert_subset (mem_insert_self _ _) (hsub.trans (subset_insert _ _)), he.card, he.zero⟩

omit h hb in
/-- A further tetrahedron compatible with every member of the family. -/
def Fits (q : ℝ) (v : α → I → E) (f : I → E) : Prop :=
  Shape q f ∧ ∀ i a j, -q < ⟪f i, v a j⟫

/-- All transversals are compatible with the original family. -/
theorem pick_fits (w : I → α) : Fits q v (pick v w) :=
  ⟨h.pick_shape hb w, fun i a j => h.dot (w i) a i j⟩

theorem update_fits (hq : 0 < q) (w : I → α) (i : I) {x : E}
    (hx : x ∈ region q (other v i) (triangles v i)) :
    Fits q v (Function.update (pick v w) i x) := by
  have : Nonempty α := ⟨w i⟩
  have hd (a : α) (j : I) : -q < ⟪x, v a j⟫ := by
    by_cases hj : j = i
    · subst j
      exact (neg_lt_zero.mpr hq).trans_le (hq.le.trans (hb.le.trans
        ((h.facets hb i).close_region (h.other_small hb i) hq hb.le hx (h.in_region hb _ a))))
    exact hx.2.1 _ (in_other v a hj)
  have hf (k : I) (a : α) (j : I) :
      -q < ⟪Function.update (pick v w) i x k, v a j⟫ := by
    by_cases he : k = i
    · subst k
      rw [Function.update_self]
      exact hd a j
    rw [Function.update_of_ne he]
    exact h.dot (w k) _ _ _
  refine ⟨⟨?_, ?_, ?_⟩, hf⟩
  · intro j
    by_cases he : j = i
    · subst j; rw [Function.update_self]; exact hx.1
    rw [Function.update_of_ne he]
    exact (h.shape (w j)).1 j
  · intro j k
    by_cases he : k = i
    · subst k
      rw [Function.update_self]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, real_inner_self_eq_norm_sq, hx.1, one_pow]
        linarith
      rw [Function.update_of_ne hj, real_inner_comm]
      exact hd (w j) j
    rw [Function.update_of_ne he]
    exact hf j (w k) k
  · have hm : (univ.erase i).image (pick v w) ∈ triangles v i :=
      mem_image.mpr ⟨w, mem_univ _, rfl⟩
    have he : univ.image (Function.update (pick v w) i x) =
        insert x ((univ.erase i).image (pick v w)) := by
      rw [split_image _ i, Function.update_self]
      apply congrArg (insert x)
      exact image_congr fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    have hv := (hx.2.2 _ hm).zero
    rw [← he] at hv
    simpa using hv

end Box

namespace Box

variable [Fintype α] {X : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    (v : X → α → I → E) (hv : ∀ a i, Continuous fun x => v x a i)
    (h : ∀ x, Box q (v x)) (hb : q < cutoff) (hq : 0 < q)

def select (w : I → α) : C(X, I → E) :=
  ⟨fun x => pick (v x) w, continuous_pi fun i => hv (w i) i⟩

include h hb hq

private theorem step (w : I → α) (i : I) (a : α) :
    ∃ H : (select v hv w).Homotopy (select v hv (Function.update w i a)),
      ∀ t x, Fits q (v x) (H (t, x)) := by
  have : Nonempty α := ⟨a⟩
  let pts (p : α × Other i) : C(X, E) := ⟨_, hv p.1 p.2⟩
  let coord (b : α) : C(X, E) := ⟨_, hv b i⟩
  obtain ⟨H, hH⟩ := Facets.parametric (points := fun x => other (v x) i)
    (faces := fun x => triangles (v x) i) pts (fun _ => rfl) (fun x => (h x).facets hb i)
    (fun x => (h x).other_small hb i) hq hb.le (coord (w i)) (coord a)
    (fun x => (h x).in_region hb i (w i)) (fun x => (h x).in_region hb i a)
  let g (p : unitInterval × X) := Function.update (pick (v p.2) w) i (H p)
  have gc : Continuous g := by
    apply continuous_pi
    intro j
    by_cases he : j = i
    · subst j
      simpa only [g, Function.update_self] using! H.continuous
    simpa only [g, Function.update_of_ne he] using! (hv (w j) j).comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × X → X))
  refine ⟨⟨⟨g, gc⟩, ?_, ?_⟩, fun t x => (h x).update_fits hb hq w i (hH t x)⟩
  · intro x
    change Function.update (pick (v x) w) i (H (0, x)) = pick (v x) w
    rw [H.apply_zero]
    exact Function.update_eq_self _ _
  intro x
  change Function.update (pick (v x) w) i (H (1, x)) = pick (v x) (Function.update w i a)
  rw [H.apply_one]
  funext j
  by_cases he : j = i
  · subst j
    simp [coord, pick]
  simp [pick, Function.update_of_ne he]

/-- Continuous choices of transversals can be joined through compatible tetrahedra,
one column at a time. -/
theorem homotopy (a b : α) :
    ∃ H : (select v hv (fun _ => a)).Homotopy (select v hv (fun _ => b)),
      ∀ t x, Fits q (v x) (H (t, x)) := by
  have he (s : Finset I) :
      ∃ H : (select v hv (fun _ => a)).Homotopy
        (select v hv (fun i => if i ∈ s then b else a)),
        ∀ t x, Fits q (v x) (H (t, x)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun i : I => if i ∈ (∅ : Finset I) then b else a) =
        (fun _ => a) by simp]
      exact ⟨.refl _, fun _ x => (h x).pick_fits hb _⟩
    | @insert i s hn ih =>
      obtain ⟨H, hH⟩ := ih
      have hh : (fun j => if j ∈ insert i s then b else a) =
          Function.update (fun j => if j ∈ s then b else a) i b := by
        funext j
        by_cases e : j = i
        · subst j; simp
        simp [e]
      rw [hh]
      obtain ⟨F, hF⟩ := step v hv h hb hq (fun j => if j ∈ s then b else a) i b
      refine ⟨H.trans F, fun t x => ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply]
      split
      · exact hH _ _
      · exact hF _ _
  have hh := he univ
  rw [show (fun i : I => if i ∈ univ then b else a) = (fun _ => b) by simp] at hh
  exact hh

end Box

end GHSpheres.Katz

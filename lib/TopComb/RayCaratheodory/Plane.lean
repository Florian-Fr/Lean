module

public import TopComb.RayCaratheodory.Cycles
public import TopComb.RayCaratheodory.Faces

@[expose] public section

/-!
# Directed triangles in the plane

Orient each edge by its determinant with the origin. In a directed
two-colour square, a point of the third colour would have to see all
four vertices on the same side of its line, unless a directed triangle
already exists. The determinant identity then gives opposite strict
signs on a diagonal.
-/

noncomputable section

namespace TopComb.RayCaratheodory.Plane

open Finset
open scoped Classical

/-- The Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The oriented double area of the triangle with the origin. -/
def area (x : Point) : Point →ₗ[ℝ] ℝ where
  toFun y := x 0 * y 1 - x 1 * y 0
  map_add' y z := by simp; ring
  map_smul' r y := by simp; ring

lemma swap (x y : Point) : area y x = -area x y := by
  change y 0 * x 1 - y 1 * x 0 = -(x 0 * y 1 - x 1 * y 0)
  ring

lemma area_chain {a b c w : Point} (ab : 0 < area a b) (bc : 0 < area b c)
    (wa : 0 < area w a) (wb : 0 < area w b) (wc : 0 < area w c) : 0 < area a c := by
  have eq : area w b * area a c = area w a * area b c + area w c * area a b := by
    simp [area]
    ring
  have h := add_pos (mul_pos wa bc) (mul_pos wc ab)
  rw [← eq] at h
  exact pos_of_mul_pos_right h wb.le

lemma reverse_chain {a b c w : Point} (ab : 0 < area a b) (bc : 0 < area b c)
    (aw : 0 < area a w) (bw : 0 < area b w) (cw : 0 < area c w) : 0 < area a c := by
  have rev (x) : area (-w) x = area x w := by simp [area]; ring
  exact area_chain (w := -w) ab bc (by rwa [rev]) (by rwa [rev]) (by rwa [rev])

/-- The line through a chosen point and the origin meets the hull of the other colours. -/
def Lines (A : Fin 3 → Finset Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ A k,
    ∃ t : ℝ, t • x ∈ convexHull ℝ ((A i : Set Point) ∪ (A j : Set Point))

/-- Only noncollinearity of differently coloured pairs with zero is needed. -/
def Noncollinear (A : Fin 3 → Finset Point) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, area x y ≠ 0

/-- Vertices carry colour labels. -/
abbrev Vertex (A : Fin 3 → Finset Point) := Σ i, ↥(A i)

variable {A : Fin 3 → Finset Point}

/-- The coordinates of a vertex. -/
def pt (a : Vertex A) : Point := a.2.val

/-- Positive determinant on a pair of different colours. -/
def Edge (a b : Vertex A) : Prop := a.1 ≠ b.1 ∧ 0 < area (pt a) (pt b)

lemma orient (gp : Noncollinear A) (a b : Vertex A) (ne : a.1 ≠ b.1) :
    Edge a b ∨ Edge b a := by
  have h : area (pt a) (pt b) ≠ 0 := gp _ _ ne _ a.2.2 _ b.2.2
  rcases h.lt_or_gt with u | u
  · exact Or.inr ⟨ne.symm, by rw [swap]; exact neg_pos.mpr u⟩
  · exact Or.inl ⟨ne, u⟩

lemma asymmetric (a b : Vertex A) (ab : Edge a b) (ba : Edge b a) : False := by
  have h := ba.2
  rw [swap] at h
  exact ab.2.not_ge (neg_pos.mp h).le

lemma incoming (gp : Noncollinear A) (line : Lines A) (a : Vertex A) : ∃ b, Edge b a := by
  obtain ⟨i, j, ij, ik, jk⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ a.1 ∧ j ≠ a.1 := by
    generalize a.1 = k
    fin_cases k <;> decide
  obtain ⟨t, m⟩ := line i j _ ij ik jk (pt a) a.2.2
  by_contra! h
  have pos (b : Vertex A) (e : b.1 ≠ a.1) : 0 < area (pt a) (pt b) :=
    ((orient gp b a e).resolve_left (h b)).2
  have sub : (A i : Set Point) ∪ (A j : Set Point) ⊆ {x | 0 < area (pt a) x} := by
    rintro x (u | u)
    · exact pos ⟨i, x, u⟩ ik
    · exact pos ⟨j, x, u⟩ jk
  have z := convexHull_min sub (convex_halfSpace_gt (area (pt a)).isLinear 0) m
  change 0 < area (pt a) (t • pt a) at z
  rw [map_smul, smul_eq_mul, show area (pt a) (pt a) = 0 by simp [area, mul_comm], mul_zero] at z
  exact lt_irrefl _ z

/-- The planar line condition forces a directed triangle. -/
lemma triangle (ne : ∀ i, (A i).Nonempty) (gp : Noncollinear A) (line : Lines A) :
    ∃ a b c : Vertex A, Edge a b ∧ Edge b c ∧ Edge c a := by
  have : Nonempty (Vertex A) := ⟨0, _, (ne 0).choose_spec⟩
  by_contra fail
  have skip {a b c : Vertex A} (ab : Edge a b) (bc : Edge b c) (diff : a.1 ≠ c.1) :
      Edge a c :=
    (orient gp a c diff).resolve_right fun ca => fail ⟨a, b, c, ab, bc, ca⟩
  obtain ⟨a, b, c, d, ab, bc, cd, da, ac, bd⟩ := (short_circuit Sigma.fst Edge
    (fun _ _ e => e.1) (orient gp) asymmetric (incoming gp line)).resolve_left fail
  obtain ⟨i, ia, ib⟩ : ∃ i : Fin 3, i ≠ a.1 ∧ i ≠ b.1 := by
    by_cases u : (0 : Fin 3) ≠ a.1 ∧ (0 : Fin 3) ≠ b.1
    · exact ⟨0, u⟩
    by_cases v : (1 : Fin 3) ≠ a.1 ∧ (1 : Fin 3) ≠ b.1
    · exact ⟨1, v⟩
    exact ⟨2, by omega, by omega⟩
  let w : Vertex A := ⟨i, _, (ne i).choose_spec⟩
  have ic : i ≠ c.1 := ac ▸ ia
  have id : i ≠ d.1 := bd ▸ ib
  rcases orient gp w a ia with wa | aw
  · have wb := skip wa ab ib
    have wc := skip wb bc ic
    have wd := skip wc cd id
    have x := area_chain ab.2 bc.2 wa.2 wb.2 wc.2
    have y := area_chain cd.2 da.2 wc.2 wd.2 wa.2
    rw [swap] at y
    exact x.not_ge (neg_pos.mp y).le
  · have dw := skip da aw id.symm
    have cw := skip cd dw ic.symm
    have bw := skip bc cw ib.symm
    have x := reverse_chain ab.2 bc.2 aw.2 bw.2 cw.2
    have y := reverse_chain cd.2 da.2 cw.2 dw.2 aw.2
    rw [swap] at y
    exact x.not_ge (neg_pos.mp y).le

/-- Theorem 1.5, the planar line condition. -/
theorem planar (ne : ∀ i, (A i).Nonempty) (gp : Noncollinear A) (line : Lines A) :
    ∃ f, Covers A f := by
  obtain ⟨a, b, c, ab, bc, ca⟩ := triangle ne gp line
  let f (i : Fin 3) := if i = a.1 then pt a else if i = b.1 then pt b else pt c
  have fa : f a.1 = pt a := by simp [f]
  have fb : f b.1 = pt b := by simp [f, ab.1.symm]
  have fc : f c.1 = pt c := by simp [f, ca.1, bc.1.symm]
  refine ⟨f, fun i => ?_, ?_⟩
  · have h1 := ab.1
    have h2 := bc.1
    have h3 := ca.1
    have split : i = a.1 ∨ i = b.1 ∨ i = c.1 := by omega
    rcases split with rfl | rfl | rfl
    · rw [fa]
      exact a.2.2
    · rw [fb]
      exact b.2.2
    · rw [fc]
      exact c.2.2
  let g : Fin 3 → Point := ![pt a, pt b, pt c]
  let u : Fin 3 → ℝ := ![area (pt b) (pt c), area (pt c) (pt a), area (pt a) (pt b)]
  refine hull_zero (u := u) (b := g) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact bc.2.le
    · exact ca.2.le
    · exact ab.2.le
  · rw [Fin.sum_univ_three]
    exact add_pos (add_pos bc.2 ca.2) ab.2
  · rw [Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [g, u, area] <;> ring
  · intro i
    fin_cases i
    · exact ⟨a.1, fa⟩
    · exact ⟨b.1, fb⟩
    · exact ⟨c.1, fc⟩

end TopComb.RayCaratheodory.Plane

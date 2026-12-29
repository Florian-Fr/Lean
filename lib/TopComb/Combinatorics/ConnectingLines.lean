module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TopComb.Combinatorics.DeBruijnErdos
public import TopComb.OrdinaryPoints.PointConfigurations
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The number of lines determined by a finite set of points

N. G. de Bruijn and P. Erdős, *On a combinatorial problem*, Indag. Math. 10 (1948), 421–423,
Corollary to Theorem 1: `n` points in the real projective plane that are not all on a line
determine at least `n` lines. If they determine exactly `n` lines, then `n - 1` of them are on a
line.

* `TopComb.card_le_ncard_connectingLines_projective` and
  `TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq`: the inequality and the case of
  equality in the projective space of a vector space of any dimension over an ordered field.
* `TopComb.card_le_ncard_connectingLines_affine` and
  `TopComb.exists_mem_line_of_ncard_connectingLines_eq`: the same for points in an affine space.
* `TopComb.card_le_ncard_connectingLines_realProjectivePlane`: both parts for the real projective
  plane.
* `TopComb.sylvester_gallai_projective`: the Sylvester–Gallai theorem in projective spaces over an
  ordered field.
* `TopComb.three_le_ncard_ordinaryLines`: there are at least three lines through exactly two of the
  points, for points in an affine plane over an ordered field.

The inequalities hold over every field. The case of equality follows from the theorem of de Bruijn
and Erdős, since a finite projective plane has no line with exactly two points.
-/

@[expose] public section

open Finset Module
open scoped LinearAlgebra.Projectivization

namespace TopComb

namespace ConnectingLines

/-- Let any two points of a finite set `S` be on a line in the family `Λ`, let two lines in `Λ`
with two common points be equal, and let every line in `Λ` contain two points of `S` but not all.
Then `Λ` has at least `|S|` lines. If there are exactly `|S|` lines, then all points of `S` but one
are on a line in `Λ`, or every line in `Λ` contains at least three points of `S`. -/
theorem card_le_ncard_and {P L : Type*} (I : P → L → Prop) (S : Finset P) (Λ : Set L)
    (hS : S.Nontrivial) (hjoin : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ l ∈ Λ, I p l ∧ I q l)
    (huniq : ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ p q, p ≠ q → I p l → I q l → I p m → I q m → l = m)
    (htwo : ∀ l ∈ Λ, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ I p l ∧ I q l)
    (hproper : ∀ l ∈ Λ, ∃ p ∈ S, ¬ I p l) :
    #S ≤ Λ.ncard ∧ (Λ.ncard = #S →
      (∃ x ∈ S, ∃ l ∈ Λ, ¬ I x l ∧ ∀ y ∈ S, y ≠ x → I y l) ∨
        ∀ l ∈ Λ, ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ I p l ∧ I q l ∧ I r l) := by
  classical
  have : Nontrivial S := hS.coe_sort
  let φ : L → Finset S := fun l => univ.filter fun x => I x l
  have hφ (l) (x : S) : x ∈ φ l ↔ I x l := by simp [φ]
  have hinj : Set.InjOn φ Λ := by
    intro l hl m hm h
    obtain ⟨p, hp, q, hq, hpq, hpl, hql⟩ := htwo l hl
    exact huniq l hl m hm p q hpq hpl hql ((hφ m ⟨p, hp⟩).1 (h ▸ (hφ l _).2 hpl))
      ((hφ m ⟨q, hq⟩).1 (h ▸ (hφ l _).2 hql))
  let T : Finset (Finset S) := (φ '' Λ).toFinite.toFinset
  have hT (A) : A ∈ T ↔ ∃ l ∈ Λ, φ l = A := by simp [T]
  have hcard : #T = Λ.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ _, hinj.ncard_image]
  have hprop : ∀ A ∈ T, A ≠ univ := by
    intro A hA
    obtain ⟨l, hl, rfl⟩ := (hT A).1 hA
    obtain ⟨p, hp, hpl⟩ := hproper l hl
    exact fun h => hpl ((hφ l ⟨p, hp⟩).1 (h ▸ mem_univ _))
  have hpair : ∀ x y, x ≠ y → ∃! A, A ∈ T ∧ x ∈ A ∧ y ∈ A := by
    intro x y hxy
    obtain ⟨l, hl, hx, hy⟩ := hjoin x x.2 y y.2 fun h => hxy (Subtype.ext h)
    refine ⟨φ l, ⟨(hT _).2 ⟨l, hl, rfl⟩, (hφ l x).2 hx, (hφ l y).2 hy⟩, ?_⟩
    rintro A ⟨hA, hxA, hyA⟩
    obtain ⟨m, hm, rfl⟩ := (hT A).1 hA
    rw [huniq m hm l hl x y (fun h => hxy (Subtype.ext h)) ((hφ m x).1 hxA) ((hφ m y).1 hyA) hx hy]
  refine ⟨by simpa [hcard] using card_le_card_of_existsUnique_pair hprop hpair, fun heq => ?_⟩
  rcases nearPencil_or_projectivePlane_of_card_eq hprop hpair (by simp [hcard, heq]) with
    ⟨x, hx⟩ | ⟨k, hk, -, hTk, -⟩
  · obtain ⟨l, hl, hlx⟩ := (hT {x}ᶜ).1 (hx ▸ mem_insert_self _ _)
    refine Or.inl ⟨x, x.2, l, hl, fun h => ?_, fun y hy hyx => (hφ l ⟨y, hy⟩).1 ?_⟩
    · have := (hφ l x).2 h
      simp [hlx] at this
    · rw [hlx]
      simpa [Subtype.ext_iff] using hyx
  · refine Or.inr fun l hl => ?_
    have h3 : 2 < #(φ l) := by
      rw [hTk _ ((hT _).2 ⟨l, hl, rfl⟩)]
      omega
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := two_lt_card_iff.1 h3
    exact ⟨p, p.2, q, q.2, r, r.2, fun h => hpq (Subtype.ext h), fun h => hpr (Subtype.ext h),
      fun h => hqr (Subtype.ext h), (hφ l p).1 hp, (hφ l q).1 hq, (hφ l r).1 hr⟩

end ConnectingLines

/-! ### Points in an affine space -/

section Affine

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

variable (K) in
/-- The lines that contain at least two points of a set `S` in an affine space. -/
def affineConnectingLines (S : Set P) : Set (AffineSubspace K P) :=
  {L | finrank K L.direction = 1 ∧ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ∈ L ∧ q ∈ L}

/-- A line with two different points `p` and `q` is the line through `p` and `q`. -/
theorem eq_line_of_mem {L : AffineSubspace K P} (hL : finrank K L.direction = 1) {p q : P}
    (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) : L = line[K, p, q] := by
  have h4 : line[K, p, q] ≤ L := affineSpan_le.2 (Set.insert_subset hp
    (Set.singleton_subset_iff.2 hq))
  have : FiniteDimensional K L.direction := Module.finite_of_finrank_pos (by omega)
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨p, left_mem_affineSpan_pair K p q⟩ h4).symm
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h4)
    ((OrdinaryPoints.finrank_direction_pair hpq).trans hL.symm)

theorem mem_affineConnectingLines_iff {S : Set P} {L : AffineSubspace K P} :
    L ∈ affineConnectingLines K S ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[K, p, q] := by
  constructor
  · rintro ⟨hL, p, hp, q, hq, hpq, hpL, hqL⟩
    exact ⟨p, hp, q, hq, hpq, eq_line_of_mem hL hpq hpL hqL⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨OrdinaryPoints.finrank_direction_pair hpq, p, hp, q, hq, hpq,
      left_mem_affineSpan_pair K p q, right_mem_affineSpan_pair K p q⟩

private theorem affine_aux (S : Finset P) (h : ¬Collinear K (S : Set P)) :
    #S ≤ (affineConnectingLines K (S : Set P)).ncard ∧
      ((affineConnectingLines K (S : Set P)).ncard = #S →
        (∃ x ∈ S, ∃ l ∈ affineConnectingLines K (S : Set P), x ∉ l ∧ ∀ y ∈ S, y ≠ x → y ∈ l) ∨
        ∀ l ∈ affineConnectingLines K (S : Set P), ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ l ∧ q ∈ l ∧ r ∈ l) := by
  refine ConnectingLines.card_le_ncard_and (fun p l => p ∈ l) S _ ?_ ?_ ?_ (fun l hl => hl.2) ?_
  · rw [← Finset.nontrivial_coe, ← Set.not_subsingleton_iff]
    exact fun hs => h (hs.induction_on (collinear_empty K P) fun x => collinear_singleton K x)
  · intro p hp q hq hpq
    exact ⟨_, mem_affineConnectingLines_iff.2 ⟨p, hp, q, hq, hpq, rfl⟩,
      left_mem_affineSpan_pair K p q, right_mem_affineSpan_pair K p q⟩
  · intro l hl m hm p q hpq h1 h2 h3 h4
    rw [eq_line_of_mem hl.1 hpq h1 h2, eq_line_of_mem hm.1 hpq h3 h4]
  · intro l hl
    by_contra! hcon
    have : FiniteDimensional K (vectorSpan K (l : Set P)) := by
      rw [← AffineSubspace.direction_eq_vectorSpan]
      exact Module.finite_of_finrank_eq_succ hl.1
    refine h ((collinear_iff_finrank_le_one.2 ?_).subset hcon)
    rw [← AffineSubspace.direction_eq_vectorSpan]
    exact hl.1.le

/-- **Lines determined by points in an affine space** (N. G. de Bruijn and P. Erdős, *On a
combinatorial problem*, 1948, Corollary to Theorem 1). A finite set of `n` points in an affine space
that are not all on a line determines at least `n` lines. -/
theorem card_le_ncard_connectingLines_affine (S : Finset P) (h : ¬Collinear K (S : Set P)) :
    #S ≤ (affineConnectingLines K (S : Set P)).ncard := (affine_aux S h).1

/-- **Lines determined by points in an affine space, case of equality** (N. G. de Bruijn and
P. Erdős, *On a combinatorial problem*, 1948, Corollary to Theorem 1). If `n` points in an affine
space over an ordered field are not all on a line and determine exactly `n` lines, then `n - 1` of
the points are on a line. -/
theorem exists_mem_line_of_ncard_connectingLines_eq [LinearOrder K] [IsStrictOrderedRing K]
    (S : Finset P) (h : ¬Collinear K (S : Set P))
    (hcard : (affineConnectingLines K (S : Set P)).ncard = #S) :
    ∃ x ∈ S, ∃ l : AffineSubspace K P, finrank K l.direction = 1 ∧ x ∉ l ∧
      ∀ y ∈ S, y ≠ x → y ∈ l := by
  rcases (affine_aux S h).2 hcard with ⟨x, hx, l, hl, hxl, hy⟩ | h3
  · exact ⟨x, hx, l, hl.1, hxl, hy⟩
  · obtain ⟨p, hp, q, hq, hpq, hpq'⟩ := sylvester_gallai S.finite_toSet h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hal, hbl, hcl⟩ :=
      h3 _ (mem_affineConnectingLines_iff.2 ⟨p, hp, q, hq, hpq, rfl⟩)
    have h1 := hpq' a ha hal
    have h2 := hpq' b hb hbl
    have h3 := hpq' c hc hcl
    grind

/-- **Three ordinary lines** (remark in N. G. de Bruijn and P. Erdős, *On a combinatorial problem*,
1948). For a finite set of points in a plane over an ordered field that are not all on a line, there
are at least three lines that contain exactly two of the points. -/
theorem three_le_ncard_ordinaryLines [LinearOrder K] [IsStrictOrderedRing K] {S : Set P}
    (hf : S.Finite) (hS : Coplanar K S) (h : ¬Collinear K S) :
    3 ≤ (OrdinaryPoints.ordinaryLines K S).ncard := by
  have := hf.to_subtype
  obtain ⟨M, hM, h0, h1, h2⟩ := OrdinaryPoints.exists_orientedMatroid hS h
  exact h2 ▸ M.three_le_ncard_lines_two hM h0 h1

end Affine

/-! ### Points in a projective space -/

section Projective

open Projectivization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
/-- The lines that contain at least two points of a set `S` in the projective space of `V`. A line
is given by a linear subspace of dimension two. -/
def projectiveConnectingLines (S : Set (ℙ K V)) : Set (Submodule K V) :=
  {W | finrank K W = 2 ∧ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ∈ W.projectivization ∧
    q ∈ W.projectivization}

private theorem finrank_sup {p q : ℙ K V} (hpq : p ≠ q) :
    finrank K ↥(p.submodule ⊔ q.submodule) = 2 := by
  have h := finrank_span_eq_card (linearIndependent_pair_iff_ne.2 hpq)
  rwa [Matrix.range_cons_cons_empty, Submodule.span_insert, ← submodule_eq, ← submodule_eq,
    Fintype.card_fin] at h

private theorem isCollinear_of_submodule {S : Set (ℙ K V)} (W : Submodule K V) [Module.Finite K W]
    (hW : finrank K W ≤ 2) (h : ∀ p ∈ S, p ∈ W.projectivization) : IsCollinear S := by
  have h1 : Subspace.submodule W.projectivization = W := OrderIso.apply_symm_apply _ W
  exact ⟨W.projectivization, by rwa [h1], by rwa [h1], h⟩

private theorem projective_aux (S : Finset (ℙ K V)) (h : ¬IsCollinear (S : Set (ℙ K V))) :
    #S ≤ (projectiveConnectingLines K (S : Set (ℙ K V))).ncard ∧
      ((projectiveConnectingLines K (S : Set (ℙ K V))).ncard = #S →
        (∃ x ∈ S, ∃ l ∈ projectiveConnectingLines K (S : Set (ℙ K V)),
          x ∉ l.projectivization ∧ ∀ y ∈ S, y ≠ x → y ∈ l.projectivization) ∨
        ∀ l ∈ projectiveConnectingLines K (S : Set (ℙ K V)), ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ l.projectivization ∧ q ∈ l.projectivization ∧
            r ∈ l.projectivization) := by
  refine ConnectingLines.card_le_ncard_and (fun p (l : Submodule K V) => p ∈ l.projectivization) S
    (projectiveConnectingLines K (S : Set (ℙ K V))) ?_ ?_ ?_
    (fun l hl => hl.2) ?_
  · rw [← Finset.nontrivial_coe, ← Set.not_subsingleton_iff]
    exact fun hs => h (isCollinear_subsingleton _ hs)
  · intro p hp q hq hpq
    have h1 : p ∈ (p.submodule ⊔ q.submodule).projectivization :=
      (Submodule.mem_projectivization_iff_submodule_le _ _).2 le_sup_left
    have h2 : q ∈ (p.submodule ⊔ q.submodule).projectivization :=
      (Submodule.mem_projectivization_iff_submodule_le _ _).2 le_sup_right
    exact ⟨_, ⟨finrank_sup hpq, p, hp, q, hq, hpq, h1, h2⟩, h1, h2⟩
  · intro l hl m hm p q hpq h1 h2 h3 h4
    exact line_unique hpq l m hl.1 hm.1 h1 h2 h3 h4
  · intro l hl
    by_contra! hcon
    have := Module.finite_of_finrank_eq_succ hl.1
    exact h (isCollinear_of_submodule l hl.1.le hcon)

/-- **The Sylvester–Gallai theorem in projective spaces** over an ordered field (theorem of
T. Gallai in N. G. de Bruijn and P. Erdős, *On a combinatorial problem*, 1948). If finitely many
points are not all on a line, then there is a line that contains exactly two of them. -/
theorem sylvester_gallai_projective [LinearOrder K] [IsStrictOrderedRing K] (S : Finset (ℙ K V))
    (h : ¬IsCollinear (S : Set (ℙ K V))) :
    ∃ W : Submodule K V, finrank K W = 2 ∧ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ∈ W.projectivization ∧
      q ∈ W.projectivization ∧ ∀ x ∈ S, x ∈ W.projectivization → x = p ∨ x = q := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) (fun x : S => x.1.rep)
    fun x => x.1.rep_ne_zero
  let v : ℙ K V → V := fun x => (f x.rep)⁻¹ • x.rep
  have hv (x) (hx : x ∈ S) : x.submodule = K ∙ v x := by
    rw [submodule_eq]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (hf ⟨x, hx⟩))) _).symm
  have hfv (x) (hx : x ∈ S) : f (v x) = 1 := by
    simp [v, inv_mul_cancel₀ (hf ⟨x, hx⟩)]
  have hinj (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : v x = v y) : x = y :=
    submodule_injective ((hv x hx).trans (hxy ▸ (hv y hy).symm))
  have hnc : ¬Collinear K ((S.image v : Finset V) : Set V) := by
    intro hc
    obtain ⟨x, hx⟩ : S.Nonempty := by
      by_contra! h0
      exact h (h0 ▸ by simp)
    obtain ⟨w, hw⟩ := (collinear_iff_of_mem (p₀ := v x) (by simpa using ⟨x, hx, rfl⟩)).1 hc
    have hfin : finrank K (Submodule.span K {v x, w}) ≤ 2 := by
      have := finrank_span_le_card (R := K) ({v x, w} : Set V)
      refine this.trans ?_
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact card_le_two
    have := Module.Finite.span_of_finite K (Set.toFinite {v x, w})
    refine h (isCollinear_of_submodule (Submodule.span K {v x, w}) hfin fun y hy => ?_)
    refine (Submodule.mem_projectivization_iff_submodule_le _ _).2 ?_
    rw [hv y hy, Submodule.span_singleton_le_iff_mem]
    obtain ⟨r, hr⟩ := hw (v y) (by simpa using ⟨y, hy, rfl⟩)
    rw [hr, vadd_eq_add]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))
  obtain ⟨a, ha, b, hb, hab, hS⟩ := sylvester_gallai (finite_toSet _) hnc
  simp only [coe_image, Set.mem_image, mem_coe] at ha hb
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  have hpq : p ≠ q := fun h => hab (h ▸ rfl)
  refine ⟨_, finrank_sup hpq, p, hp, q, hq, hpq,
    (Submodule.mem_projectivization_iff_submodule_le _ _).2 le_sup_left,
    (Submodule.mem_projectivization_iff_submodule_le _ _).2 le_sup_right, fun x hx hxW => ?_⟩
  rw [Submodule.mem_projectivization_iff_submodule_le, hv p hp, hv q hq, hv x hx,
    Submodule.span_singleton_le_iff_mem, ← Submodule.span_insert, Submodule.mem_span_pair] at hxW
  obtain ⟨s, t, hst⟩ := hxW
  have hst1 : s + t = 1 := by
    have := congrArg f hst
    simpa [hfv p hp, hfv q hq, hfv x hx] using this
  have := hS (v x) (by simpa using ⟨x, hx, rfl⟩) ?_
  · exact this.imp (hinj x hx p hp) (hinj x hx q hq)
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module, ← hst, ← hst1, add_sub_cancel_right]

/-- **Lines determined by points in a projective space** (N. G. de Bruijn and P. Erdős, *On a
combinatorial problem*, 1948, Corollary to Theorem 1). A finite set of `n` points that are not all
on a line determines at least `n` lines. The paper states this for the real projective plane. -/
theorem card_le_ncard_connectingLines_projective (S : Finset (ℙ K V))
    (h : ¬IsCollinear (S : Set (ℙ K V))) :
    #S ≤ (projectiveConnectingLines K (S : Set (ℙ K V))).ncard := (projective_aux S h).1

/-- **Lines determined by points in a projective space, case of equality** (N. G. de Bruijn and
P. Erdős, *On a combinatorial problem*, 1948, Corollary to Theorem 1). If `n` points in a projective
space over an ordered field are not all on a line and determine exactly `n` lines, then `n - 1` of
the points are on a line. The paper states this for the real projective plane. -/
theorem exists_mem_projectivization_of_ncard_connectingLines_eq [LinearOrder K]
    [IsStrictOrderedRing K] (S : Finset (ℙ K V)) (h : ¬IsCollinear (S : Set (ℙ K V)))
    (hcard : (projectiveConnectingLines K (S : Set (ℙ K V))).ncard = #S) :
    ∃ x ∈ S, ∃ W : Submodule K V, finrank K W = 2 ∧ x ∉ W.projectivization ∧
      ∀ y ∈ S, y ≠ x → y ∈ W.projectivization := by
  rcases (projective_aux S h).2 hcard with ⟨x, hx, l, hl, hxl, hy⟩ | h3
  · exact ⟨x, hx, l, hl.1, hxl, hy⟩
  · obtain ⟨W, hW, p, hp, q, hq, hpq, hpW, hqW, hall⟩ := sylvester_gallai_projective S h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hal, hbl, hcl⟩ :=
      h3 W ⟨hW, p, hp, q, hq, hpq, hpW, hqW⟩
    have h1 := hall a ha hal
    have h2 := hall b hb hbl
    have h3 := hall c hc hcl
    grind

/-- In a projective space of dimension at least one, a set is collinear if and only if it is contained
in a line. -/
theorem isCollinear_iff_exists_finrank_eq_two (hV : 2 ≤ finrank K V) (S : Set (ℙ K V)) :
    IsCollinear S ↔ ∃ W : Submodule K V, finrank K W = 2 ∧ ∀ p ∈ S, p ∈ W.projectivization := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have key : ∀ (k : ℕ) (W : Submodule K V), finrank K W + k = 2 →
      ∃ W' : Submodule K V, finrank K W' = 2 ∧ W ≤ W' := by
    intro k
    induction k with
    | zero => exact fun W h => ⟨W, h, le_rfl⟩
    | succ k ih =>
      intro W h
      obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top W (by
        rintro rfl
        rw [finrank_top] at h
        omega) rfl
      obtain ⟨W', h1, h2⟩ := ih (W ⊔ K ∙ v) (by rw [Submodule.finrank_sup_span_singleton hv]; omega)
      exact ⟨W', h1, le_sup_left.trans h2⟩
  constructor
  · rintro ⟨M, -, hM, hS⟩
    obtain ⟨W, h1, h2⟩ := key (2 - finrank K M.submodule) M.submodule (by omega)
    refine ⟨W, h1, fun p hp => ?_⟩
    have h3 : M ≤ W.projectivization := (OrderIso.le_symm_apply _).2 h2
    exact h3 (hS hp)
  · rintro ⟨W, hW, hS⟩
    exact isCollinear_of_submodule W hW.le hS

/-- **Corollary to Theorem 1** of N. G. de Bruijn and P. Erdős, *On a combinatorial problem* (1948),
for the real projective plane: if `n` points are not all on a line, then at least `n` lines contain
two or more of them. If there are exactly `n` such lines, then `n - 1` of the points are on a
line. -/
theorem card_le_ncard_connectingLines_realProjectivePlane (S : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (h : ∀ W : Submodule ℝ (Fin 3 → ℝ), finrank ℝ W = 2 → ∃ p ∈ S, p ∉ W.projectivization) :
    #S ≤ (projectiveConnectingLines ℝ (S : Set (ℙ ℝ (Fin 3 → ℝ)))).ncard ∧
      ((projectiveConnectingLines ℝ (S : Set (ℙ ℝ (Fin 3 → ℝ)))).ncard = #S →
        ∃ x ∈ S, ∃ W : Submodule ℝ (Fin 3 → ℝ), finrank ℝ W = 2 ∧ x ∉ W.projectivization ∧
          ∀ y ∈ S, y ≠ x → y ∈ W.projectivization) := by
  have h' : ¬IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    rw [isCollinear_iff_exists_finrank_eq_two (by simp)]
    rintro ⟨W, hW, hS⟩
    obtain ⟨p, hp, hpW⟩ := h W hW
    exact hpW (hS p hp)
  exact ⟨card_le_ncard_connectingLines_projective S h',
    exists_mem_projectivization_of_ncard_connectingLines_eq S h'⟩

end Projective

end TopComb

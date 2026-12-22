module

public import FanCovering.Zigzag
public import TopComb.Kneser.UniformDefect
public import Mathlib.Topology.ShrinkingLemma

/-!
# Evenly distributed subsets of spheres

Theorems 1 and 2 of Ky Fan, *Evenly distributed subsets of Sⁿ and a combinatorial
application* (Pacific J. Math. 98, 1982).

For the geometric theorem, shrink the open cover of poles to a closed cover and take
cones over its members in the northern hemisphere of the next sphere. The alternating
intersection of the cones and their antipodes must lie on the equator. For the
combinatorial theorem, apply the zig-zag theorem to the uniform set system and take
the first `n + 2` terms. Indices start at zero, so the even positions here are the odd
positions in the paper.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Examples
open scoped RealInnerProductSpace

namespace FanCovering

variable {n m : ℕ}

private theorem le_of_strictMono {r : ℕ} {f : Fin r → Fin m} (hf : StrictMono f) : r ≤ m := by
  simpa using Fintype.card_le_of_injective f hf.injective

/-! ### The combinatorial theorem -/

/-- **Theorem 2 of Fan (1982).** If every color class of `k`-sets is intersecting, the
number of colors is at least `n + 2`. There is a sequence of this length, strictly
increasing in color, whose even and odd positions have disjoint unions. -/
theorem theorem_2 {α : Type*} [Finite α] {k : ℕ} (hk : 1 ≤ k) (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcard : 2 * k + n ≤ Nat.card α)
    (f : {s : Finset α // s.card = k} → Fin m)
    (hf : ∀ s t, f s = f t → ¬ Disjoint s.val t.val) :
    n + 2 ≤ m ∧ ∃ u : Fin (n + 2) → {s : Finset α // s.card = k},
      StrictMono (fun j => f (u j)) ∧
      Disjoint (⋃ j : Fin (n + 2), ⋃ _ : Even (j : ℕ), ((u j).val : Set α))
        (⋃ j : Fin (n + 2), ⋃ _ : ¬ Even (j : ℕ), ((u j).val : Set α)) := by
  let N := Nat.card α
  let e := (Finite.equivFin α).symm.toEmbedding
  let g : kSets N k → {s : Finset α // s.card = k} :=
    fun s => ⟨s.val.map e, (Finset.card_map e).trans s.property⟩
  let col : (kneserGraph (kSets N k)).Coloring (Fin m) :=
    SimpleGraph.Coloring.mk (fun s => f (g s)) fun {s t} hst heq =>
      hf (g s) (g t) heq ((Finset.disjoint_map e).mpr hst.2)
  have hF : ∅ ∉ kSets N k := by
    change ¬ (∅ : Finset (Fin N)).card = k
    simpa using (Nat.ne_of_gt hk).symm
  have hcd := (cd_eq_colorabilityDefect hF).trans (colorabilityDefect_kSets 2 N hk)
  obtain ⟨v, hv, hvadj⟩ := theorem_4_2 hm hF hcd col
  have hlen : n + 2 ≤ N - 2 * (k - 1) := by dsimp [N]; omega
  let u := fun j => g (v (Fin.castLE hlen j))
  have hu : StrictMono (fun j => f (u j)) := hv.comp (Fin.strictMono_castLE hlen)
  refine ⟨le_of_strictMono hu, u, hu, Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨l, hl, hy⟩ := mem_iUnion₂.mp hy
  have h := (hvadj (Fin.castLE hlen j) (Fin.castLE hlen l) hj hl).2
  exact Finset.disjoint_left.mp ((Finset.disjoint_map e).mpr h) hx hy

/-! ### The open cover of poles -/

/-- The open hemisphere with pole `p`. -/
def fanHemisphere (p : Sphere n) : Set (Sphere n) :=
  {x | 0 < ⟪p.val, x.val⟫}

private theorem isClosed_exists_sphere {X : Type*} [TopologicalSpace X]
    (P : X → Sphere n → Prop) (h : IsClosed {z : X × Sphere n | P z.1 z.2}) :
    IsClosed {x | ∃ y, P x y} := by
  have heq : {x | ∃ y, P x y} = Prod.fst '' {z : X × Sphere n | P z.1 z.2} := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      exact ⟨b, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ h

/-- For a closed subset of the sphere, the poles whose open hemispheres contain the
whole subset form an open set. -/
theorem isOpen_poles {A : Set (Sphere n)} (hA : IsClosed A) :
    IsOpen {p | A ⊆ fanHemisphere p} := by
  have hc : Continuous (fun z : Sphere n × Sphere n => ⟪z.1.val, z.2.val⟫) := by fun_prop
  have h := isClosed_exists_sphere
    (fun p x : Sphere n => x ∈ A ∧ ⟪p.val, x.val⟫ ≤ 0)
    ((hA.preimage continuous_snd).inter (isClosed_le hc continuous_const))
  convert h.isOpen_compl using 1
  ext p
  simp [Set.subset_def, fanHemisphere]

private theorem neg_image_subset {A : Set (Sphere n)} {p : Sphere n}
    (h : A ⊆ fanHemisphere (-p)) : (fun x => -x) '' A ⊆ fanHemisphere p := by
  rintro _ ⟨x, hx, rfl⟩
  change 0 < ⟪p.val, -x.val⟫
  rw [inner_neg_right, ← inner_neg_left]
  exact h hx

/-! ### Suspension of a closed cover -/

private def horizontal (y : Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => y.val i.succ

private theorem continuous_horizontal :
    Continuous (horizontal (n := n)) := by
  unfold horizontal
  fun_prop

private theorem horizontal_neg (y : Sphere (n + 1)) : horizontal (-y) = -horizontal y := by
  ext
  rfl

private theorem horizontal_ne_zero {y : Sphere (n + 1)} (hy : y.val 0 = 0) :
    horizontal y ≠ 0 := by
  intro h
  have hzero : y.val = 0 := by
    ext i
    cases i using Fin.cases with
    | zero => exact hy
    | succ j => exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z j) h
  have hnorm : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

private theorem exists_direction (y : Sphere (n + 1)) :
    ∃ p : Sphere n, horizontal y = ‖horizontal y‖ • p.val := by
  by_cases h : horizontal y = 0
  · obtain ⟨p⟩ := sphere_nonempty n
    exact ⟨p, by simp [h]⟩
  · exact ⟨⟨NormedSpace.normalize (horizontal y),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩,
      (NormedSpace.norm_smul_normalize _).symm⟩

/-- The northern cone over a subset of the equator. The horizontal-coordinate equation
allows any direction at the north pole. -/
private def northernCone (F : Set (Sphere n)) : Set (Sphere (n + 1)) :=
  {y | 0 ≤ y.val 0 ∧ ∃ p ∈ F, horizontal y = ‖horizontal y‖ • p.val}

private theorem isClosed_northernCone {F : Set (Sphere n)} (hF : IsClosed F) :
    IsClosed (northernCone F) := by
  have hp := continuous_horizontal (n := n) |>.comp (continuous_fst (Y := Sphere n))
  have hc : Continuous (fun y : Sphere (n + 1) => y.val 0) := by fun_prop
  have h := isClosed_exists_sphere
    (fun (y : Sphere (n + 1)) p => p ∈ F ∧ horizontal y = ‖horizontal y‖ • p.val)
    ((hF.preimage continuous_snd).inter
      (isClosed_eq hp (hp.norm.smul (continuous_subtype_val.comp continuous_snd))))
  exact (isClosed_le (continuous_const (y := (0 : ℝ))) hc).inter h

private theorem mem_of_mem_northernCone {F : Set (Sphere n)} {y : Sphere (n + 1)}
    {p : Sphere n} (hy : y.val 0 = 0) (hp : horizontal y = ‖horizontal y‖ • p.val)
    (h : y ∈ northernCone F) : p ∈ F := by
  obtain ⟨-, q, hq, hq'⟩ := h
  have heq : p = q := Subtype.ext
    (smul_right_injective _ (norm_ne_zero_iff.mpr (horizontal_ne_zero hy)) (hp.symm.trans hq'))
  exact heq.symm ▸ hq

private theorem neg_direction {y : Sphere (n + 1)} {p : Sphere n}
    (hp : horizontal y = ‖horizontal y‖ • p.val) :
    horizontal (-y) = ‖horizontal (-y)‖ • (-p).val := by
  rw [horizontal_neg, norm_neg]
  change -horizontal y = ‖horizontal y‖ • -p.val
  rw [smul_neg, ← hp]

private theorem equator_of_cones {F G : Set (Sphere n)} {y : Sphere (n + 1)}
    (h : y ∈ northernCone F) (h' : -y ∈ northernCone G) : y.val 0 = 0 :=
  le_antisymm (neg_nonneg.mp h'.1) h.1

/-- Coning the members of an ordinary antipode-free closed cover gives an antipodal
cover of the next sphere. -/
private def suspendedCover {M : ℕ} (F : Fin (M + 1) → Set (Sphere n))
    (hcov : ⋃ i, F i = univ) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i, ∀ p ∈ F i, -p ∉ F i) : AntipodalCover (n + 1) M where
  A i := northernCone (F i)
  closed i := isClosed_northernCone (hclosed i)
  disj i y h h' := by
    have hy := equator_of_cones h h'
    have hy' : (-y).val 0 = 0 := neg_eq_zero.mpr hy
    obtain ⟨p, hp⟩ := exists_direction y
    exact hdisj i p (mem_of_mem_northernCone hy hp h)
      (mem_of_mem_northernCone hy' (neg_direction hp) h')
  cover y := by
    have north (z : Sphere (n + 1)) (hz : 0 ≤ z.val 0) : ∃ i, z ∈ northernCone (F i) := by
      obtain ⟨p, hp⟩ := exists_direction z
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ p : p ∈ ⋃ i, F i)
      exact ⟨i, hz, p, hi, hp⟩
    rcases le_total 0 (y.val 0) with hy | hy
    · obtain ⟨i, hi⟩ := north y hy
      exact ⟨i, .inl hi⟩
    · obtain ⟨i, hi⟩ := north (-y) (neg_nonneg.mpr hy)
      exact ⟨i, .inr hi⟩

/-- A closed cover of the sphere by antipode-free sets has an alternating intersection
of length `n + 2`. Both signs occur, forcing the suspended intersection onto the equator. -/
theorem alternating_closed_cover (hm : 1 ≤ m) (F : Fin m → Set (Sphere n))
    (hcov : ⋃ i, F i = univ) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i, ∀ p ∈ F i, -p ∉ F i) :
    ∃ i : Fin (n + 2) → Fin m, StrictMono i ∧
      ∃ p, ∀ j : Fin (n + 2), (if Even (j : ℕ) then -p else p) ∈ F (i j) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i, hi, y, hy⟩ := theorem_1_1 (suspendedCover F hcov hclosed hdisj)
  change ∀ j : Fin (n + 2), (if Even (j : ℕ) then -y else y) ∈ northernCone (F (i j)) at hy
  have h0 : -y ∈ northernCone (F (i 0)) := by simpa using hy 0
  have h1 : y ∈ northernCone (F (i 1)) := by simpa using hy 1
  have heq := equator_of_cones h1 h0
  obtain ⟨p, hp⟩ := exists_direction y
  refine ⟨i, hi, p, fun j => ?_⟩
  specialize hy j
  by_cases hj : Even (j : ℕ)
  · rw [ite_eq_left hj] at hy ⊢
    exact mem_of_mem_northernCone (neg_eq_zero.mpr heq) (neg_direction hp) hy
  · rw [ite_eq_right hj] at hy ⊢
    exact mem_of_mem_northernCone heq hp hy

/-- **Theorem 1 of Fan (1982)**, with colors in a finite set `Fin m` (Fan labels the sets by
integers). For an evenly distributed family of nonempty closed sets, suppose that no member and
the antipode of a member of the same color lie together in an open hemisphere. There are at
least `n + 2` colors, and `n + 2` members of increasing colors whose alternating signed union
lies in one open hemisphere. -/
theorem theorem_1 {ι : Type*} (_hn : 1 ≤ n) (hm : 1 ≤ m) (A : ι → Set (Sphere n))
    (_hne : ∀ a, (A a).Nonempty) (hclosed : ∀ a, IsClosed (A a))
    (hcov : ∀ p, ∃ a, A a ⊆ fanHemisphere p)
    (f : ι → Fin m) (hf : ∀ a b, f a = f b → ∀ p,
      ¬ (A a ∪ (fun x => -x) '' A b) ⊆ fanHemisphere p) :
    n + 2 ≤ m ∧ ∃ u : Fin (n + 2) → ι, StrictMono (fun j => f (u j)) ∧
      ∃ p, (⋃ j : Fin (n + 2), if Even (j : ℕ) then (fun x => -x) '' A (u j)
        else A (u j)) ⊆ fanHemisphere p := by
  let G : Fin m → Set (Sphere n) := fun i => {p | ∃ a, f a = i ∧ A a ⊆ fanHemisphere p}
  have hGopen (i) : IsOpen (G i) := by
    have heq : G i = ⋃ a, ⋃ _ : f a = i, {p | A a ⊆ fanHemisphere p} := by
      ext p
      simp [G]
    rw [heq]
    exact isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_poles (hclosed a)
  have hGcov : ⋃ i, G i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨a, ha⟩ := hcov p
    exact mem_iUnion.mpr ⟨f a, a, rfl, ha⟩
  obtain ⟨F, hFcov, hFclosed, hFG⟩ :=
    exists_iUnion_eq_closed_subset hGopen (fun _ => toFinite _) hGcov
  have hFdisj : ∀ i, ∀ p ∈ F i, -p ∉ F i := by
    intro i p hp hp'
    obtain ⟨a, ha, ha'⟩ := hFG i hp
    obtain ⟨b, hb, hb'⟩ := hFG i hp'
    exact hf a b (ha.trans hb.symm) p (union_subset ha' (neg_image_subset hb'))
  obtain ⟨i, hi, p, hp⟩ := alternating_closed_cover hm F hFcov hFclosed hFdisj
  have hchoice := fun j => hFG (i j) (hp j)
  unfold G at hchoice
  simp only [mem_ofPred_eq] at hchoice
  choose u hu hA using hchoice
  refine ⟨le_of_strictMono hi, u, ?_, p, iUnion_subset fun j => ?_⟩
  · simpa only [hu] using hi
  · specialize hA j
    by_cases hj : Even (j : ℕ)
    · rw [ite_eq_left hj] at hA ⊢
      exact neg_image_subset hA
    · rw [ite_eq_right hj] at hA ⊢
      exact hA

end FanCovering

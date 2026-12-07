module

public import TopologicalFLM.SheetHeightCertificate
public import TopologicalFLM.Stars

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets

open Height Topology CategoryTheory
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

private def color (g : Key V → Bool) (v : V) :=
  xor (decide (v < t.s v)) (g (key t.s {v}))

private theorem color_flip (g : Key V → Bool) (v : V) : color t g (t.s v) = !(color t g v) := by
  have eq : key t.s {t.s v} = key t.s {v} := (key_eq _ t.ss).2 (Or.inr (by simp))
  have ne : t.s v ≠ v := fun h => t.noPair {v} (K.singleton_mem v) v (by simp) (by simp [h])
  rcases lt_or_gt_of_ne ne with h | h <;> simp [color,t.ss v,eq,h,not_lt_of_gt h]

private theorem pair_order {x y : V} (hxy : x ≠ y) (l : List V) (hn : l.Nodup)
    (hm : ∀ v, v ∈ l ↔ v ∈ ({x,y} : Finset V)) : l = [x,y] ∨ l = [y,x] := by
  apply List.perm_pair.mp
  apply (List.perm_ext_iff_of_nodup hn (by simp [hxy])).2
  intro v
  simpa using hm v

private theorem recolor : ∀ a b c d : Bool,
    xor c d = xor a b → xor a c = xor b d := by decide

private theorem color_edge (g : Key V → Bool) {x y : V} (he : Satisfies g (equation t.s {x,y})) :
    color t g x = color t g y := by
  by_cases hxy : x = y
  · rw [hxy]
  have esx : ({x,y} : Finset V).erase x = {y} := by ext z; simp; grind
  have esy : ({x,y} : Finset V).erase y = {x} := by ext z; simp; grind
  have hs := pair_order hxy (({x,y} : Finset V).sort (· ≤ ·)) (Finset.sort_nodup _ _) (by simp)
  have ho := pair_order hxy (ordered t.s {x,y}) (FaceOrder.nodup _ _) (FaceOrder.mem _ _)
  apply recolor
  rcases hs with hs | hs <;> rcases ho with ho | ho <;>
    simpa [Satisfies,equation,hs,ho,esx,esy,changes,Bool.xor_comm] using he

/-- A solution on edges gives a locally constant antipodal sign on the realization. -/
theorem index_zero_of_exact_one (h : Exact t.s K 1) : IndexLE t.map 0 := by
  obtain ⟨g,hg⟩ := h
  have same {a : Finset V} (ha : a ∈ K) {v w : V} (hv : v ∈ a) (hw : w ∈ a) :
      color t g v = color t g w := by
    by_cases e : v = w
    · rw [e]
    have he : ({v,w} : Finset V) ∈ K := K.isRelLowerSet_faces.mem_of_le ha
      (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)) (by simp)
    exact color_edge t g (hg _ he (Finset.card_pair e))
  have nonempty (x : K.Realization) := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  let label (x : K.Realization) := color t g (nonempty x).choose
  have value (x : K.Realization) {v : V} (hv : v ∈ x.val.support) : label x = color t g v :=
    same (K.support_mem x) (nonempty x).choose_spec hv
  have flip (x : K.Realization) : label (t.map x) = !(label x) := by
    obtain ⟨v,hv⟩ := nonempty x
    have hv' : t.s v ∈ (t.map x).val.support := by
      apply Finsupp.mem_support_iff.mpr
      change Neighborhood.coord K (t.map x) (t.s v) ≠ 0
      rw [t.coord]
      change x.val (t.s (t.s v)) ≠ 0
      rw [t.ss v]
      exact Finsupp.mem_support_iff.mp hv
    rw [value _ hv',value _ hv,color_flip]
  let sign (x : K.Realization) : ℝ := if label x then 1 else -1
  have cont : Continuous sign := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨v,hv⟩ := nonempty x
    apply (continuousAt_const (x := x) (y := sign x)).congr_of_eventuallyEq
    filter_upwards [(Stars.open_star K v).mem_nhds (AbstractSimplicialComplex.Realization.pos_of_mem_support K x hv)] with y hy
    have hv' : v ∈ y.val.support := Finsupp.mem_support_iff.mpr (show 0 < y.val v from hy).ne'
    simp only [sign,value _ hv,value _ hv']
  apply indexLE_of_coordinates (d := 0) (fun _ => sign) (fun _ => cont)
  · intro _ x
    simp only [sign,flip]
    cases label x <;> norm_num
  · intro x
    exact ⟨0,by cases h : label x <;> simp [sign,h]⟩

/-- Solvability of the first system is equivalent to vanishing of the singular sheet class. -/
theorem exact_one_iff_class_zero : Exact t.s K 1 ↔ sheetClass t = 0 :=
  ⟨fun h => sheet_index t 0 (index_zero_of_exact_one t h) 0 (by decide),
    fun h => exact_of_power_zero t 0 h⟩

theorem class_zero_iff_index_zero : sheetClass t = 0 ↔ IndexLE t.map 0 :=
  ⟨fun h => index_zero_of_exact_one t ((exact_one_iff_class_zero t).2 h),
    fun h => sheet_index t 0 h 0 (by decide)⟩

/-- The executable detects vanishing of the first class for every facet presentation. -/
theorem compute_zero_iff (fs : Facets V) (hp : Presents K fs) (L : ℕ) :
    compute t.s gaussian fs L = 0 ↔ sheetClass t = 0 := by
  constructor
  · intro h
    apply (exact_one_iff_class_zero t).1
    have hb : 1 ≤ depth 8 L := by
      change 0 < 8 * (Nat.log 2 L + 1)^2
      positivity
    apply (exact_iff t.s K fs hp 1 _ hb).1
    apply (gaussian_correct _).1
    by_contra hn
    have he := Nat.le_findGreatest (P := fun k =>
      gaussian (system t.s (expand fs (depth 8 L)) k) ≠ true) hb hn
    change 1 ≤ compute t.s gaussian fs L at he
    omega
  · intro hz
    have hc := computed_power_nonzero t fs hp L
    generalize he : compute t.s gaussian fs L = k at hc ⊢
    cases k with
    | zero => rfl
    | succ n => exact (hc (Height.persist (sheetClass t) (n := 0) hz (Nat.zero_le n))).elim

/-- For the actual quotient projection, height zero detects a continuous global section. -/
theorem class_zero_iff_section : sheetClass t = 0 ↔
    ∃ s : C(QuotientSpace t,K.Realization), ∀ b, OrbitCover.projection t.map (s b) = b := by
  let := OrbitCover.signs t.map t.map_involutive
  constructor
  · intro hz
    obtain ⟨U,hU,hs⟩ := Height.DoubleCover.sections_of_index (d := 0) t.principal_cover
      ((class_zero_iff_index_zero t).1 hz)
    have mem (b : QuotientSpace t) : b ∈ U 0 := by
      obtain ⟨i,hi⟩ := hU b
      have e : i = 0 := Fin.ext (by omega)
      exact e ▸ hi
    obtain ⟨s,h⟩ := hs 0
    exact ⟨s.comp ⟨fun b => ⟨b,mem b⟩,continuous_id.subtype_mk _⟩,fun b => h ⟨b,mem b⟩⟩
  · rintro ⟨s,hs⟩
    have eq : TopCat.ofHom s ≫ TopCat.ofHom (OrbitCover.projection t.map) =
        𝟙 (TopCat.of (QuotientSpace t)) := ConcreteCategory.hom_ext _ _ hs
    have hz : TopCat.singularCohomologyMap (TopCat.ofHom (OrbitCover.projection t.map)) 1
        (sheetClass t) = 0 := Height.DoubleCover.pull_class_zero _
          (Height.DoubleCover.chosenLabel t.principal_cover)
    have he := congrArg (fun f => (TopCat.singularCohomologyMap f 1) (sheetClass t)) eq
    simpa only [TopCat.singularCohomologyMap_comp,ModuleCat.comp_apply,hz,map_zero,
      TopCat.singularCohomologyMap_id,ModuleCat.id_apply] using he.symm

/-- Whenever the certified lower bound meets a witnessed mapping-index upper bound,
the output is the singular cohomological height. -/
theorem height_of_matching_index (fs : Facets V) (hp : Presents K fs) (L : ℕ)
    (h : IndexLE t.map (compute t.s gaussian fs L)) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) := by
  refine ⟨fun _ => computed_power_nonzero t fs hp L,?_⟩
  rintro (_|n) hn
  · exact Nat.zero_le _
  by_contra! he
  exact hn (sheet_index t _ h n he)

/-- The program computes the exact height whenever the square of the class vanishes. -/
theorem height_of_square_zero (fs : Facets V) (hp : Presents K fs) (L : ℕ)
    (hz : power (sheetClass t) 1 = 0) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) := by
  refine ⟨fun _ => computed_power_nonzero t fs hp L,?_⟩
  rintro (_|n) hn
  · exact Nat.zero_le _
  cases n with
  | zero =>
    by_contra! he
    exact hn ((compute_zero_iff t fs hp L).1 (by omega))
  | succ n => exact (hn (Height.persist _ hz (by omega))).elim

/-- Only detection of vanishing in degrees at least two remains for exact positive height. -/
theorem height_of_higher_detection [Fintype V]
    (detect : ∀ n, Exact t.s K (n+2) → power (sheetClass t) (n+1) = 0)
    (fs : Facets V) (hp : Presents K fs) (L : ℕ) (hn : 2 ≤ Fintype.card V)
    (hl : Fintype.card V ≤ L) (hf : fs.length ≤ L) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) := by
  apply height t (sheetClass t) _ (sheet_index t) gaussian gaussian_correct fs hp L hn hl hf
  intro n
  refine ⟨exact_of_power_zero t n,?_⟩
  cases n with
  | zero => exact (exact_one_iff_class_zero t).1
  | succ n => exact detect n

end TopologicalFLM.Algorithms.Sheets

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import TopComb.ShellabilityObstructions.Basic

/-!
# Obstructions to shellability of dimension one and two

* `TopComb.ShellabilityObstructions.isObstruction_iff_of_dimension_one`: **the only obstruction to
  shellability of dimension one** is the complex of two disjoint edges.
* `TopComb.ShellabilityObstructions.IsObstruction.ncard_vertices_le`: **obstructions of dimension
  two have at most seven vertices**.
* `TopComb.ShellabilityObstructions.exists_not_isNonpureShellable_restrict`: every finite complex of
  dimension two that is not shellable has an induced subcomplex with four to seven vertices that is
  not shellable.

The proof follows M. L. Wachs. For a vertex `v` the triangles without `v` are attached first, then
the triangles that meet one of them in the edge opposite to `v`, then the other ones. In the paper
the second group is seen to be connected by the homology sequence of Mayer and Vietoris. Here this
is an elementary argument with cocycles modulo two
(`TopComb.ShellabilityObstructions.ShellableFamily.exists_coboundary`).

## References

* M. L. Wachs, *Obstructions to shellability*, arXiv:math/9707216.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ShellabilityObstructions

variable {V : Type*} [DecidableEq V]

/-! ### Connectivity of shellable families -/

namespace ShellableFamily

variable {T : Finset (Finset V)} {v : V}

/-- A property that is constant on each member of a shellable family is constant on the union of the
members with at least two elements. -/
theorem prop_of_prop (hT : ShellableFamily T) {g : V → Prop}
    (hg : ∀ F ∈ T, ∀ p ∈ F, ∀ q ∈ F, g p → g q) {F G : Finset V} (hF : F ∈ T) (hG : G ∈ T)
    (hFc : 2 ≤ F.card) (hGc : 2 ≤ G.card) {p q : V} (hp : p ∈ F) (hq : q ∈ G) (h : g p) : g q := by
  induction hT generalizing F G p q with
  | empty => simp at hF
  | @insert T E hT ha ih =>
    have ih' := @ih fun F hF => hg F (mem_insert_of_mem hF)
    -- the last set and an earlier one
    have key : ∀ G ∈ T, 2 ≤ E.card → 2 ≤ G.card → ∃ H ∈ T, 2 ≤ H.card ∧ ∃ z ∈ E, z ∈ H := by
      intro G hG hc _
      obtain ⟨H, hH, x, hx, -, hs⟩ := ha.2.2 G hG
      obtain ⟨z, hz, hzx⟩ := exists_mem_ne (s := E) (by omega) x
      refine ⟨H, hH, ?_, z, hz, hs z hz hzx⟩
      by_contra hlt
      have h1 : H.card ≤ ({z} : Finset V).card := by rw [card_singleton]; omega
      have h2 := eq_of_subset_of_card_le (singleton_subset_iff.mpr (hs z hz hzx)) h1
      exact ha.2.1 H hH (h2 ▸ singleton_subset_iff.mpr hz)
    have hE := hg E (mem_insert_self _ _)
    rcases mem_insert.mp hF with rfl | hF' <;> rcases mem_insert.mp hG with rfl | hG'
    · exact hE p hp q hq h
    · obtain ⟨H, hH, hHc, z, hz, hzH⟩ := key G hG' hFc hGc
      exact ih' hH hG' hHc hGc hzH hq (hE p hp z hz h)
    · obtain ⟨H, hH, hHc, z, hz, hzH⟩ := key F hF' hGc hFc
      exact hE z hz q hq (ih' hF' hH hFc hHc hp hzH h)
    · exact ih' hF' hG' hFc hGc hp hq h

/-- The links in a shellable family of triangles are connected. -/
theorem prop_of_prop_link (hT : ShellableFamily T) (hc : ∀ F ∈ T, F.card = 3) {g : V → Prop}
    (hg : ∀ F ∈ T, v ∈ F → ∀ p ∈ F.erase v, ∀ q ∈ F.erase v, g p → g q) {F G : Finset V}
    (hF : F ∈ T) (hvF : v ∈ F) (hG : G ∈ T) (hvG : v ∈ G) {p q : V} (hp : p ∈ F.erase v)
    (hq : q ∈ G.erase v) (h : g p) : g q := by
  have hL := hT.link (v := v) fun h => by simpa using hc _ h
  have hmem : ∀ F ∈ T, v ∈ F → F.erase v ∈ (T.filter (v ∈ ·)).image (·.erase v) :=
    fun F hF hv => mem_image_of_mem _ (mem_filter.mpr ⟨hF, hv⟩)
  refine hL.prop_of_prop (fun E hE => ?_) (hmem F hF hvF) (hmem G hG hvG) ?_ ?_ hp hq h
  · obtain ⟨E', hE', rfl⟩ := mem_image.mp hE
    exact hg E' (mem_filter.mp hE').1 (mem_filter.mp hE').2
  · rw [card_erase_of_mem hvF, hc F hF]
  · rw [card_erase_of_mem hvG, hc G hG]

/-- A shellable family of triangles with members that contain `v` and members that do not contain
`v` has two such members with a common edge. -/
theorem exists_erase_subset (hT : ShellableFamily T) (hc : ∀ F ∈ T, F.card = 3)
    (h1 : ∃ F ∈ T, v ∈ F) (h2 : ∃ G ∈ T, v ∉ G) :
    ∃ F ∈ T, v ∈ F ∧ ∃ G ∈ T, v ∉ G ∧ F.erase v ⊆ G := by
  induction hT with
  | empty => simp at h1
  | @insert T E hT ha ih =>
    by_cases h : (∃ F ∈ T, v ∈ F) ∧ ∃ G ∈ T, v ∉ G
    · obtain ⟨F, hF, hv, G, hG, h'⟩ := ih (fun F hF => hc F (mem_insert_of_mem hF)) h.1 h.2
      exact ⟨F, mem_insert_of_mem hF, hv, G, mem_insert_of_mem hG, h'⟩
    by_cases hv : v ∈ E
    · obtain ⟨G, hG, hvG⟩ := h2
      have hG' := (mem_insert.mp hG).resolve_left fun e => hvG (e ▸ hv)
      obtain ⟨H, hH, x, hx, -, hs⟩ := ha.2.2 G hG'
      have hvH : v ∉ H := fun hvH => h ⟨⟨H, hH, hvH⟩, G, hG', hvG⟩
      have hxv : v = x := by
        by_contra hne
        exact hvH (hs v hv hne)
      exact ⟨E, mem_insert_self _ _, hv, H, mem_insert_of_mem hH, hvH, fun y hy =>
        hs y (mem_of_mem_erase hy) (hxv ▸ ne_of_mem_erase hy)⟩
    · obtain ⟨F, hF, hvF⟩ := h1
      have hF' := (mem_insert.mp hF).resolve_left fun e => hv (e ▸ hvF)
      obtain ⟨H, hH, x, hx, -, hs⟩ := ha.2.2 F hF'
      have hvH : v ∈ H := by
        by_contra hvH
        exact h ⟨⟨F, hF', hvF⟩, H, hH, hvH⟩
      have hsub : E.erase x ⊆ H.erase v := fun y hy => mem_erase.mpr
        ⟨fun e => hv (e ▸ mem_of_mem_erase hy), hs y (mem_of_mem_erase hy) (ne_of_mem_erase hy)⟩
      have he : E.erase x = H.erase v := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem hx, card_erase_of_mem hvH, hc E (mem_insert_self _ _),
          hc H (mem_insert_of_mem hH)])
      exact ⟨H, mem_insert_of_mem hH, hvH, E, mem_insert_self _ _, hv, he ▸ erase_subset _ _⟩

/-- **The first cohomology group modulo two of a shellable family of triangles vanishes.** Let `c`
be a symmetric function on pairs that is additive on the triangles of the family. Then there is `f`
with `c p q = f p + f q` for all edges. -/
theorem exists_coboundary (hT : ShellableFamily T) (hcard : ∀ F ∈ T, F.card = 3)
    {c : V → V → ZMod 2} (hsymm : ∀ p q, c p q = c q p)
    (hc : ∀ F ∈ T, ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, p ≠ q → q ≠ r → p ≠ r → c p q + c q r = c p r) :
    ∃ f : V → ZMod 2, ∀ F ∈ T, ∀ p ∈ F, ∀ q ∈ F, p ≠ q → c p q = f p + f q := by
  induction hT with
  | empty => exact ⟨0, by simp⟩
  | @insert T E hT ha ih =>
    obtain ⟨f, hf⟩ := ih (fun F hF => hcard F (mem_insert_of_mem hF))
      fun F hF => hc F (mem_insert_of_mem hF)
    have hE := hc E (mem_insert_self _ _)
    -- two edges of the last triangle are sufficient
    have key : ∀ (f : V → ZMod 2) (x y z : V), E = {x, y, z} → x ≠ y → y ≠ z → x ≠ z →
        c x y = f x + f y → c y z = f y + f z →
        ∀ p ∈ E, ∀ q ∈ E, p ≠ q → c p q = f p + f q := by
      rintro f x y z rfl hxy hyz hxz h1 h2
      have h3 : c x z = f x + f z := by
        rw [← hE x (by simp) y (by simp) z (by simp) hxy hyz hxz, h1, h2, add_assoc,
          ← add_assoc (f y), CharTwo.add_self_eq_zero, zero_add]
      have h1' : c y x = f y + f x := by rw [hsymm, h1, add_comm]
      have h2' : c z y = f z + f y := by rw [hsymm, h2, add_comm]
      have h3' : c z x = f z + f x := by rw [hsymm, h3, add_comm]
      intro p hp q hq hpq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | assumption
    rcases T.eq_empty_or_nonempty with rfl | ⟨G, hG⟩
    · obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := card_eq_three.mp (hcard E (mem_insert_self _ _))
      refine ⟨fun q => if q = y then 0 else c y q, fun F hF => ?_⟩
      obtain rfl : F = E := by simpa using hF
      refine key _ x y z he hxy hyz hxz ?_ ?_
      · simp [hxy, hsymm x y]
      · simp [hyz.symm]
    obtain ⟨H, hH, x, hx, -, hs⟩ := ha.2.2 G hG
    obtain ⟨y, z, hyz, he⟩ := card_eq_two.mp (show (E.erase x).card = 2 by
      rw [card_erase_of_mem hx, hcard E (mem_insert_self _ _)])
    have hyE : y ∈ E.erase x := he ▸ mem_insert_self _ _
    have hzE : z ∈ E.erase x := he ▸ mem_insert_of_mem (mem_singleton_self z)
    obtain ⟨hyx, hyE⟩ := mem_erase.mp hyE
    obtain ⟨hzx, hzE⟩ := mem_erase.mp hzE
    have hEx : E = {x, y, z} := by rw [← insert_erase hx, he]
    have hyzf := hf H hH y (hs y hyE hyx) z (hs z hzE hzx) hyz
    by_cases hxT : ∃ G' ∈ T, x ∈ G'
    · obtain ⟨G', hG', hxG'⟩ := hxT
      obtain ⟨H', hH', x', hx', hxG'', hs'⟩ := ha.2.2 G' hG'
      have hxx' : x ≠ x' := fun e => hxG'' (e ▸ hxG')
      refine ⟨f, fun F hF => (mem_insert.mp hF).elim ?_ (hf F)⟩
      rintro rfl
      by_cases hyx' : y = x'
      · have hzx' : z ≠ x' := fun e => hyz (hyx'.trans e.symm)
        refine key f x z y (by rw [hEx, pair_comm]) hzx.symm hyz.symm hyx.symm
          (hf H' hH' x (hs' x hx hxx') z (hs' z hzE hzx') hzx.symm) ?_
        rw [hsymm, hyzf, add_comm]
      · exact key f x y z hEx hyx.symm hyz hzx.symm
          (hf H' hH' x (hs' x hx hxx') y (hs' y hyE hyx') hyx.symm) hyzf
    · push Not at hxT
      refine ⟨Function.update f x (f y + c x y), fun F hF => ?_⟩
      rcases mem_insert.mp hF with rfl | hF
      · refine key _ x y z hEx hyx.symm hyz hzx.symm ?_ ?_
        · rw [Function.update_self, Function.update_of_ne hyx, add_right_comm,
            CharTwo.add_self_eq_zero, zero_add]
        · rw [Function.update_of_ne hyx, Function.update_of_ne hzx, hyzf]
      · intro p hp q hq hpq
        rw [Function.update_of_ne (fun e : p = x => hxT F hF (e ▸ hp)),
          Function.update_of_ne (fun e : q = x => hxT F hF (e ▸ hq))]
        exact hf F hF p hp q hq hpq

/-- **Connectivity of the second group of triangles.** Let `T` be a shellable family of triangles
such that the triangles without `v` form a shellable family as well. Call a triangle `{v, p, q}`
special if `{p, q}` lies in a triangle without `v`. If a property is constant on the edges opposite
to `v` of the special triangles, it is constant on their union. -/
theorem prop_of_prop_special (hT : ShellableFamily T) (hc : ∀ F ∈ T, F.card = 3)
    (hT' : ShellableFamily (T.filter (v ∉ ·))) {g : V → Prop}
    (hg : ∀ E ∈ T, v ∈ E → (∃ G ∈ T, v ∉ G ∧ E.erase v ⊆ G) →
      ∀ p ∈ E.erase v, ∀ q ∈ E.erase v, g p → g q)
    {E₁ E₂ G₁ G₂ : Finset V} (hE₁ : E₁ ∈ T) (hv₁ : v ∈ E₁) (hE₂ : E₂ ∈ T) (hv₂ : v ∈ E₂)
    (hG₁ : G₁ ∈ T) (hw₁ : v ∉ G₁) (hG₂ : G₂ ∈ T) (hw₂ : v ∉ G₂) (h₁ : E₁.erase v ⊆ G₁)
    (h₂ : E₂.erase v ⊆ G₂) {p q : V} (hp : p ∈ E₁.erase v) (hq : q ∈ E₂.erase v) (h : g p) :
    g q := by
  classical
  let γ : V → ZMod 2 := fun x => if g x then 1 else 0
  let c : V → V → ZMod 2 := fun x y =>
    if ∃ G ∈ T, v ∉ G ∧ x ∈ G ∧ y ∈ G then 0 else γ x + γ y
  have hγ : ∀ x y, (g x ↔ g y) → γ x = γ y := fun x y h => by simp only [γ, h]
  -- the values on the triangles that contain `v`
  have hcv : ∀ F ∈ T, v ∈ F → ∀ x ∈ F, ∀ y ∈ F, x ≠ y → c x y = γ x + γ y := by
    intro F hF hv x hx y hy hxy
    by_cases hex : ∃ G ∈ T, v ∉ G ∧ x ∈ G ∧ y ∈ G
    swap
    · exact ite_eq_right hex
    rw [show c x y = 0 from ite_eq_left hex]
    obtain ⟨G, hG, hvG, hxG, hyG⟩ := hex
    have hx' : x ∈ F.erase v := mem_erase.mpr ⟨fun e => hvG (e ▸ hxG), hx⟩
    have hy' : y ∈ F.erase v := mem_erase.mpr ⟨fun e => hvG (e ▸ hyG), hy⟩
    have he : ({x, y} : Finset V) = F.erase v := eq_of_subset_of_card_le
      (insert_subset hx' (singleton_subset_iff.mpr hy')) (by
        rw [card_pair hxy, card_erase_of_mem hv, hc F hF])
    have hsub : F.erase v ⊆ G := he ▸ insert_subset hxG (singleton_subset_iff.mpr hyG)
    have hall := hg F hF hv ⟨G, hG, hvG, hsub⟩
    rw [hγ x y ⟨hall x hx' y hy', hall y hy' x hx'⟩, CharTwo.add_self_eq_zero]
  have hcz : ∀ F ∈ T, v ∉ F → ∀ x ∈ F, ∀ y ∈ F, c x y = 0 := fun F hF hv x hx y hy =>
    ite_eq_left ⟨F, hF, hv, hx, hy⟩
  obtain ⟨f, hf⟩ := hT.exists_coboundary hc (c := c)
    (fun x y => by
      have : (∃ G ∈ T, v ∉ G ∧ x ∈ G ∧ y ∈ G) ↔ ∃ G ∈ T, v ∉ G ∧ y ∈ G ∧ x ∈ G := by
        simp only [and_comm]
      simp only [c, this, add_comm]) (by
    intro F hF x hx y hy z hz hxy hyz hxz
    by_cases hv : v ∈ F
    · rw [hcv F hF hv x hx y hy hxy, hcv F hF hv y hy z hz hyz, hcv F hF hv x hx z hz hxz,
        add_assoc, ← add_assoc (γ y), CharTwo.add_self_eq_zero, zero_add]
    · rw [hcz F hF hv x hx y hy, hcz F hF hv y hy z hz, hcz F hF hv x hx z hz, add_zero])
  -- `f` is constant on the triangles without `v`
  have hfpq : f p = f q := by
    refine Eq.symm (hT'.prop_of_prop (g := fun x => f x = f p) (fun F hF x hx y hy hxp => ?_)
      (mem_filter.mpr ⟨hG₁, hw₁⟩) (mem_filter.mpr ⟨hG₂, hw₂⟩) (by rw [hc _ hG₁]; omega)
      (by rw [hc _ hG₂]; omega) (h₁ hp) (h₂ hq) rfl)
    obtain ⟨hF, hvF⟩ := mem_filter.mp hF
    rcases eq_or_ne x y with rfl | hxy
    · exact hxp
    · have := hf F hF x hx y hy hxy
      rw [hcz F hF hvF x hx y hy] at this
      exact (CharTwo.add_eq_zero.mp this.symm).symm.trans hxp
  -- `f + γ` is constant on the cone
  have hsum : ∀ E ∈ T, v ∈ E → ∀ x ∈ E.erase v, f x + γ x = f v + γ v := by
    intro E hE hv x hx
    obtain ⟨hxv, hx⟩ := mem_erase.mp hx
    have h1 := (hf E hE v hv x hx hxv.symm).symm.trans (hcv E hE hv v hv x hx hxv.symm)
    have h2 : (f v + f x) + (γ v + γ x) = 0 := by rw [h1, CharTwo.add_self_eq_zero]
    rw [add_add_add_comm] at h2
    exact (CharTwo.add_eq_zero.mp h2).symm
  have hγpq : γ p = γ q := by
    have := (hsum E₁ hE₁ hv₁ p hp).trans (hsum E₂ hE₂ hv₂ q hq).symm
    rw [hfpq] at this
    exact add_left_cancel this
  by_contra hgq
  simp [γ, h, hgq] at hγpq

end ShellableFamily

/-! ### Complexes of dimension at most two -/

variable {K : PreAbstractSimplicialComplex V}

open Classical in
variable (K) in
/-- The triangles of `K` with vertices in `W`. -/
noncomputable def triangles (W : Finset V) : Finset (Finset V) :=
  W.powerset.filter fun σ => σ ∈ K ∧ σ.card = 3

omit [DecidableEq V] in
theorem mem_triangles {W σ : Finset V} : σ ∈ triangles K W ↔ σ ⊆ W ∧ σ ∈ K ∧ σ.card = 3 := by
  classical exact mem_filter.trans (and_congr_left fun _ => mem_powerset)

/-- The triangles of a shellable induced subcomplex form a shellable family. -/
theorem shellableFamily_triangles (hdim : ∀ σ ∈ K, σ.card ≤ 3) {W : Finset V}
    (h : IsNonpureShellable (subcomplexOn K W)) : ShellableFamily (triangles K W) := by
  obtain ⟨T, hT, hTK⟩ := isNonpureShellable_iff_exists_family.mp h
  have hmem : ∀ F ∈ T, F ∈ subcomplexOn K W := fun F hF => ((hT.mem_iff_maximal hTK).mp hF).1
  convert hT.filter_card (n := 3) fun F hF => hdim F (hmem F hF).1
  ext σ
  rw [mem_triangles, mem_filter, hT.mem_iff_maximal hTK]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h2, coe_subset.mpr h1⟩, fun τ hτ hle =>
      (eq_of_subset_of_card_le hle (by rw [h3]; exact hdim τ hτ.1)).symm.subset⟩, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨coe_subset.mp h1.1.2, h1.1.1, h3⟩

/-- In a shellable complex a property that is constant on the edges is constant on their union. -/
theorem _root_.TopComb.IsNonpureShellable.prop_of_prop (hK : IsNonpureShellable K) {g : V → Prop}
    (hg : ∀ p q, {p, q} ∈ K → g p → g q) {a b c d : V} (hab : {a, b} ∈ K) (hne : a ≠ b)
    (hcd : {c, d} ∈ K) (hne' : c ≠ d) (h : g a) : g c := by
  obtain ⟨T, hT, hTK⟩ := isNonpureShellable_iff_exists_family.mp hK
  obtain ⟨-, F, hF, hsub⟩ := (hTK _).mp hab
  obtain ⟨-, G, hG, hsub'⟩ := (hTK _).mp hcd
  refine hT.prop_of_prop (fun E hE p hp q hq => hg p q ((hTK _).mpr ⟨insert_nonempty _ _, E, hE,
    insert_subset hp (singleton_subset_iff.mpr hq)⟩)) hF hG ?_ ?_ (hsub (mem_insert_self _ _))
    (hsub' (mem_insert_self _ _)) h
  · exact (card_pair hne).ge.trans (card_le_card hsub)
  · exact (card_pair hne').ge.trans (card_le_card hsub')

/-- **A criterion for shellability in dimension at most two.** A finite complex is shellable if its
triangles form a shellable family and its edges are connected. -/
theorem isNonpureShellable_of_triangles (hfin : K.vertices.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3)
    (h3 : ShellableFamily (triangles K hfin.toFinset))
    (hconn : ∀ g : V → Prop, (∀ p q, {p, q} ∈ K → g p → g q) → ∀ a b c d, {a, b} ∈ K → a ≠ b →
      {c, d} ∈ K → c ≠ d → g a → g c) : IsNonpureShellable K := by
  obtain ⟨T, hTK, hT⟩ := exists_generates (finite_faces_of_finite_vertices hfin)
  refine (isNonpureShellable_iff_of_generates hTK hT).mpr ?_
  have hanti : ∀ F ∈ T, ∀ G ∈ T, F ⊆ G → F = G := fun F hF G hG h =>
    Subset.antisymm h (((hT F).mp hF).2 ((hT G).mp hG).1 h)
  have hTmem : ∀ F ∈ T, F ∈ K := fun F hF => ((hT F).mp hF).1
  have hpair : ∀ F ∈ K, ∀ p ∈ F, ∀ q ∈ F, ({p, q} : Finset V) ∈ K := fun F hF p hp q hq =>
    mem_of_subset hF (insert_subset hp (singleton_subset_iff.mpr hq)) (insert_nonempty _ _)
  have h3T : ∀ F, F ∈ K → F.card = 3 → F ∈ triangles K hfin.toFinset := fun F hF hc =>
    mem_triangles.mpr ⟨fun x hx => hfin.mem_toFinset.mpr (subset_vertices hF hx), hF, hc⟩
  have h3sub : triangles K hfin.toFinset ⊆ T.filter fun F => 2 ≤ F.card := fun F hF => by
    obtain ⟨-, h1, h2⟩ := mem_triangles.mp hF
    exact mem_filter.mpr ⟨(hT F).mpr ⟨h1, fun τ hτ hle =>
      (eq_of_subset_of_card_le hle (by rw [h2]; exact hdim τ hτ)).symm.subset⟩, by omega⟩
  -- the facets with at least two elements
  have h2 : ShellableFamily (T.filter fun F => 2 ≤ F.card) := by
    refine h3.extend h3sub fun T' h1 h2 => ?_
    obtain ⟨F, hF, hFT'⟩ := exists_of_ssubset h2
    rcases T'.eq_empty_or_nonempty with rfl | ⟨G, hG⟩
    · exact ⟨F, hF, attachable_empty (face_nonempty (hTmem F (mem_filter.mp hF).1))⟩
    have hsub : ∀ G ∈ T', G ∈ T ∧ 2 ≤ G.card := fun G hG => mem_filter.mp (h2.subset hG)
    let g : V → Prop := fun p => ∃ G ∈ T', p ∈ G
    have hex : ∃ E ∈ T.filter (fun F : Finset V => 2 ≤ F.card), E ∉ T' ∧ ∃ a ∈ E, g a := by
      by_contra hcon
      push Not at hcon
      have hg : ∀ p q, {p, q} ∈ K → g p → g q := by
        rintro p q hpq ⟨G, hG, hpG⟩
        rcases eq_or_ne p q with rfl | hne
        · exact ⟨G, hG, hpG⟩
        obtain ⟨-, E, hE, hsubE⟩ := (hTK _).mp hpq
        have hEc : 2 ≤ E.card := (card_pair hne).ge.trans (card_le_card hsubE)
        by_cases hET : E ∈ T'
        · exact ⟨E, hET, hsubE (by simp)⟩
        · exact (hcon E (mem_filter.mpr ⟨hE, hEc⟩) hET p (hsubE (by simp)) ⟨G, hG, hpG⟩).elim
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (hsub G hG).2
      obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.mp (mem_filter.mp hF).2
      exact hcon F hF hFT' c hc (hconn g hg a b c d (hpair G (hTmem G (hsub G hG).1) a ha b hb) hab
        (hpair F (hTmem F (mem_filter.mp hF).1) c hc d hd) hcd ⟨G, hG, ha⟩)
    obtain ⟨E, hE, hET', a, haE, H, hH, haH⟩ := hex
    obtain ⟨hE', hEc⟩ := mem_filter.mp hE
    have hEc' : E.card = 2 := by
      have := hdim E (hTmem E hE')
      have : E.card ≠ 3 := fun h => hET' (h1 (h3T E (hTmem E hE') h))
      omega
    obtain ⟨b, hb⟩ : ∃ b, E = {a, b} := by
      obtain ⟨b, hb⟩ := card_eq_one.mp (show (E.erase a).card = 1 by
        rw [card_erase_of_mem haE, hEc'])
      exact ⟨b, by rw [← insert_erase haE, hb]⟩
    refine ⟨E, hE, face_nonempty (hTmem E hE'), fun G hG h => hET' ?_, fun G hG => ?_⟩
    · exact hanti G (hsub G hG).1 E hE' h ▸ hG
    · have hnot : ¬ E ⊆ G := fun h => hET' (hanti E hE' G (hsub G hG).1 h ▸ hG)
      by_cases hbG : b ∈ G
      · have haG : a ∉ G := fun haG => hnot (by
          rw [hb]
          exact insert_subset haG (singleton_subset_iff.mpr hbG))
        refine ⟨G, hG, a, haE, haG, fun y hy hya => ?_⟩
        rw [hb, mem_insert, mem_singleton] at hy
        exact hy.resolve_left hya ▸ hbG
      · refine ⟨H, hH, b, hb ▸ by simp, hbG, fun y hy hyb => ?_⟩
        rw [hb, mem_insert, mem_singleton] at hy
        exact hy.resolve_right hyb ▸ haH
  -- the isolated vertices
  refine h2.extend (filter_subset _ _) fun T' h1 h2 => ?_
  obtain ⟨F, hF, hFT'⟩ := exists_of_ssubset h2
  refine ⟨F, hF, face_nonempty (hTmem F hF), fun G hG h => hFT' ?_, fun G hG => ?_⟩
  · exact hanti G (h2.subset hG) F hF h ▸ hG
  · have hnot : ¬ F ⊆ G := fun h => hFT' (hanti F hF G (h2.subset hG) h ▸ hG)
    have hFc : F.card = 1 := by
      have h3 := (face_nonempty (hTmem F hF)).card_pos
      have : ¬ 2 ≤ F.card := fun h => hFT' (h1 (mem_filter.mpr ⟨hF, h⟩))
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.mp hFc
    exact ⟨G, hG, x, mem_singleton_self x, fun h => hnot (singleton_subset_iff.mpr h),
      fun y hy hyx => (hyx (mem_singleton.mp hy)).elim⟩

/-- The edges of a complex are connected if any two of them meet. -/
theorem prop_of_prop_of_edges_meet (h : ∀ a b c d, {a, b} ∈ K → a ≠ b → {c, d} ∈ K → c ≠ d →
      a = c ∨ a = d ∨ b = c ∨ b = d) (g : V → Prop) (hg : ∀ p q, {p, q} ∈ K → g p → g q)
    (a b c d : V) (hab : {a, b} ∈ K) (hne : a ≠ b) (hcd : {c, d} ∈ K) (hne' : c ≠ d) (ha : g a) :
    g c := by
  rcases h a b c d hab hne hcd hne' with rfl | rfl | rfl | rfl
  · exact ha
  · exact hg _ _ (pair_comm c a ▸ hcd) ha
  · exact hg _ _ hab ha
  · exact hg _ _ (pair_comm c b ▸ hcd) (hg _ _ hab ha)

/-- Complexes with at most three vertices are shellable. -/
theorem isNonpureShellable_of_ncard_le_three (hfin : K.vertices.Finite)
    (h : K.vertices.ncard ≤ 3) : IsNonpureShellable K := by
  have hU : hfin.toFinset.card ≤ 3 := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
  have hsub : ∀ σ ∈ K, σ ⊆ hfin.toFinset := fun σ hσ x hx =>
    hfin.mem_toFinset.mpr (subset_vertices hσ hx)
  refine isNonpureShellable_of_triangles hfin (fun σ hσ => (card_le_card (hsub σ hσ)).trans hU) ?_
    (prop_of_prop_of_edges_meet fun a b c d hab hne hcd hne' => ?_)
  · have : triangles K hfin.toFinset ⊆ {hfin.toFinset} := fun σ hσ => by
      obtain ⟨h1, -, h3⟩ := mem_triangles.mp hσ
      exact mem_singleton.mpr (eq_of_subset_of_card_le h1 (by omega))
    rcases subset_singleton_iff.mp this with he | he
    · exact he ▸ .empty
    · obtain ⟨h1, h2, h3⟩ := mem_triangles.mp (he ▸ mem_singleton_self hfin.toFinset)
      exact he ▸ .singleton (card_pos.mp (by omega))
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have h5 : ({a, b, c, d} : Finset V) ⊆ hfin.toFinset := by
      rw [insert_subset_iff, insert_subset_iff]
      exact ⟨hsub _ hab (by simp), hsub _ hab (by simp), hsub _ hcd⟩
    have h6 : ({a, b, c, d} : Finset V).card = 4 := card_eq_four.mpr
      ⟨a, b, c, d, hne, h1, h2, h3, h4, hne', rfl⟩
    have := card_le_card h5
    omega

/-- **The only obstruction to shellability of dimension one** (M. L. Wachs, Proposition 2 of
arXiv:math/9707216) is the complex with the two facets `{a, b}` and `{c, d}`, where `a, b, c, d` are
distinct. -/
theorem isObstruction_iff_of_dimension_one (hd : dimension K = 1) : IsObstruction K ↔
    ∃ a b c d : V, [a, b, c, d].Nodup ∧ K = ofFacets ![{a, b}, {c, d}] := by
  have hdim : ∀ σ ∈ K, σ.card ≤ 2 := (dimension_eq_iff (d := 1).mp (by exact_mod_cast hd)).1
  have htri : ∀ (L : PreAbstractSimplicialComplex V) (W : Finset V), (∀ σ ∈ L, σ ∈ K) →
      triangles L W = ∅ := fun L W hL => by
    refine eq_empty_of_forall_notMem fun σ hσ => ?_
    obtain ⟨-, h1, h2⟩ := mem_triangles.mp hσ
    have := hdim σ (hL σ h1)
    omega
  constructor
  · intro hK
    have hfin := hK.finite_vertices
    have hcon : ¬ ∀ g : V → Prop, (∀ p q, {p, q} ∈ K → g p → g q) → ∀ a b c d, {a, b} ∈ K →
        a ≠ b → {c, d} ∈ K → c ≠ d → g a → g c := fun h => hK.not_shellable
      (isNonpureShellable_of_triangles hfin (fun σ hσ => (hdim σ hσ).trans (by omega))
        (htri K _ (fun _ h => h) ▸ .empty) h)
    push Not at hcon
    obtain ⟨g, hg, a, b, c, d, hab, hne, hcd, hne', ha, hc⟩ := hcon
    have hb := hg a b hab ha
    have hd' : ¬ g d := fun hd => hc (hg d c (pair_comm c d ▸ hcd) hd)
    have hac : a ≠ c := fun e => hc (e ▸ ha)
    have had : a ≠ d := fun e => hd' (e ▸ ha)
    have hbc : b ≠ c := fun e => hc (e ▸ hb)
    have hbd : b ≠ d := fun e => hd' (e ▸ hb)
    refine ⟨a, b, c, d, by simp [*], ?_⟩
    have hvert : K.vertices ⊆ (({a, b, c, d} : Finset V) : Set V) := by
      by_contra hv
      refine hc ((hK.subcomplexOn hv).prop_of_prop (g := g) (fun p q h => hg p q h.1)
        (a := a) (b := b) (c := c) (d := d) ⟨hab, ?_⟩ hne ⟨hcd, ?_⟩ hne' ha)
      · exact coe_subset.mpr (insert_subset (by simp) (by simp))
      · exact coe_subset.mpr (insert_subset (by simp) (by simp))
    refine SetLike.ext fun σ =>
      ⟨fun hσ => mem_ofFacets_iff.mpr ⟨face_nonempty hσ, ?_⟩, fun hσ => ?_⟩
    · have hmem : ∀ x ∈ σ, x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx => by
        simpa using hvert (subset_vertices hσ hx)
      have hedge : ∀ x ∈ σ, ∀ y ∈ σ, g x → g y := fun x hx y hy => hg x y
        (mem_of_subset hσ (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty _ _))
      obtain ⟨x, hx⟩ := face_nonempty hσ
      by_cases hgx : g x
      · refine ⟨0, fun y hy => ?_⟩
        have hgy := hedge x hx y hy hgx
        rcases hmem y hy with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (hc hgy).elim
        · exact (hd' hgy).elim
      · refine ⟨1, fun y hy => ?_⟩
        have hgy : ¬ g y := fun h => hgx (hedge y hy x hx h)
        rcases hmem y hy with rfl | rfl | rfl | rfl
        · exact (hgy ha).elim
        · exact (hgy hb).elim
        · simp
        · simp
    · obtain ⟨hne, j, hj⟩ := mem_ofFacets_iff.mp hσ
      fin_cases j
      · exact mem_of_subset hab hj hne
      · exact mem_of_subset hcd hj hne
  · rintro ⟨a, b, c, d, hnd, rfl⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hnd
    have hmem : ∀ σ : Finset V, σ ∈ ofFacets ![({a, b} : Finset V), {c, d}] ↔
        σ.Nonempty ∧ (σ ⊆ {a, b} ∨ σ ⊆ {c, d}) := fun σ => by
      rw [mem_ofFacets_iff, Fin.exists_fin_two]
      rfl
    have hab : ({a, b} : Finset V) ∈ ofFacets ![({a, b} : Finset V), {c, d}] :=
      (hmem _).mpr ⟨by simp, .inl Subset.rfl⟩
    have hcd : ({c, d} : Finset V) ∈ ofFacets ![({a, b} : Finset V), {c, d}] :=
      (hmem _).mpr ⟨by simp, .inr Subset.rfl⟩
    refine isObstruction_iff.mpr ⟨fun h => ?_, fun S hS => ?_⟩
    · have := h.prop_of_prop (g := fun x => x = a ∨ x = b) (fun p q hpq hp => ?_) hab h1 hcd h6
        (.inl rfl)
      · rcases this with h | h
        · exact h2 h.symm
        · exact h4 h.symm
      · rcases ((hmem _).mp hpq).2 with h | h
        · simpa using h (by simp : q ∈ ({p, q} : Finset V))
        · have hp' : p = c ∨ p = d := by simpa using h (by simp : p ∈ ({p, q} : Finset V))
          rcases hp with rfl | rfl <;> rcases hp' with e | e <;> contradiction
    · have hfin : (ofFacets ![({a, b} : Finset V), {c, d}]).vertices.Finite :=
        finite_vertices_of_finite_faces (finite_faces_ofFacets _)
      have hfin' := hfin.subset ((vertices_subcomplexOn S).trans_subset Set.inter_subset_left)
      refine isNonpureShellable_of_triangles hfin' (fun σ hσ => (hdim σ hσ.1).trans (by omega))
        (htri _ _ (fun _ h => (mem_subcomplexOn.mp h).1) ▸ .empty) (prop_of_prop_of_edges_meet
          fun p q r s hpq hne hrs hne' => ?_)
      have hpair : ∀ p q x y : V, p ≠ q → ({p, q} : Finset V) ⊆ {x, y} →
          ({p, q} : Finset V) = {x, y} := fun p q x y hne h => eq_of_subset_of_card_le h
        ((card_le_two).trans (card_pair hne).ge)
      have hS' : ¬ (({a, b} : Finset V) : Set V) ⊆ S ∨ ¬ (({c, d} : Finset V) : Set V) ⊆ S := by
        by_contra hcon
        push Not at hcon
        refine hS fun x hx => ?_
        rcases ((hmem _).mp hx).2 with h | h
        · exact hcon.1 (h (mem_singleton_self x))
        · exact hcon.2 (h (mem_singleton_self x))
      have hsame : ({p, q} : Finset V) = {r, s} := by
        rcases ((hmem _).mp hpq.1).2 with h | h <;> rcases ((hmem _).mp hrs.1).2 with h' | h'
        · rw [hpair _ _ _ _ hne h, hpair _ _ _ _ hne' h']
        · refine (hS'.elim (fun hn => hn ?_) fun hn => hn ?_).elim
          · exact hpair _ _ _ _ hne h ▸ hpq.2
          · exact hpair _ _ _ _ hne' h' ▸ hrs.2
        · refine (hS'.elim (fun hn => hn ?_) fun hn => hn ?_).elim
          · exact hpair _ _ _ _ hne' h' ▸ hrs.2
          · exact hpair _ _ _ _ hne h ▸ hpq.2
        · rw [hpair _ _ _ _ hne h, hpair _ _ _ _ hne' h']
      have : p ∈ ({r, s} : Finset V) := hsame ▸ mem_insert_self _ _
      rw [mem_insert, mem_singleton] at this
      exact this.elim .inl fun h => .inr (.inl h)

/-- **The main step** for complexes of dimension at most two with at least eight vertices: if all
proper induced subcomplexes are shellable, the complex is shellable. -/
theorem isNonpureShellable_of_eight_le (hfin : K.vertices.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3)
    (h8 : 8 ≤ K.vertices.ncard)
    (hS : ∀ S : Set V, ¬ K.vertices ⊆ S → IsNonpureShellable (subcomplexOn K S)) :
    IsNonpureShellable K := by
  have hsmall : ∀ W : Finset V, W.card ≤ 7 → IsNonpureShellable (subcomplexOn K W) := by
    intro W hW
    refine hS _ fun h => ?_
    have := Set.ncard_le_ncard h (finite_toSet W)
    rw [Set.ncard_coe_finset] at this
    omega
  have hsmallT : ∀ W : Finset V, W.card ≤ 7 → ShellableFamily (triangles K W) := fun W hW =>
    shellableFamily_triangles hdim (hsmall W hW)
  refine isNonpureShellable_of_triangles hfin hdim ?_ fun g hg a b c d hab hne hcd hne' ha => ?_
  swap
  · refine (hsmall {a, b, c, d} (card_le_four.trans (by omega))).prop_of_prop
      (g := g) (fun p q h => hg p q h.1) (a := a) (b := b) (c := c) (d := d) ⟨hab, ?_⟩ hne
        ⟨hcd, ?_⟩ hne' ha
    · exact coe_subset.mpr (insert_subset (by simp) (by simp))
    · exact coe_subset.mpr (insert_subset (by simp) (by simp))
  set U := triangles K hfin.toFinset with hU
  have hUmem : ∀ F, F ∈ U ↔ F ∈ K ∧ F.card = 3 := fun F => mem_triangles.trans
    (and_iff_right_of_imp fun h x hx => hfin.mem_toFinset.mpr (subset_vertices h.1 hx))
  have hUc : ∀ F ∈ U, F.card = 3 := fun F hF => ((hUmem F).mp hF).2
  have hUeq : ∀ F ∈ U, ∀ G ∈ U, F ⊆ G → F = G := fun F hF G hG h =>
    eq_of_subset_of_card_le h (by rw [hUc F hF, hUc G hG])
  have hWmem : ∀ {W F : Finset V}, F ∈ U → F ⊆ W → F ∈ triangles K W := fun hF h =>
    mem_triangles.mpr ⟨h, (hUmem _).mp hF⟩
  have hWU : ∀ {W F : Finset V}, F ∈ triangles K W → F ∈ U := fun hF =>
    (hUmem _).mpr (mem_triangles.mp hF).2
  have hWc : ∀ {W : Finset V}, ∀ F ∈ triangles K W, F.card = 3 := fun F hF => hUc F (hWU hF)
  rcases U.eq_empty_or_nonempty with he | ⟨F₀, hF₀⟩
  · exact he ▸ .empty
  obtain ⟨v, hv₀⟩ := face_nonempty ((hUmem F₀).mp hF₀).1
  have hvK : v ∈ K.vertices := subset_vertices ((hUmem F₀).mp hF₀).1 hv₀
  -- the triangles without `v`
  have hT₁ : ShellableFamily (U.filter (v ∉ ·)) := by
    convert shellableFamily_triangles hdim (W := hfin.toFinset.erase v) (hS _ fun h => by
      simpa using h hvK) using 1
    ext F
    rw [mem_filter, hU, mem_triangles, mem_triangles, subset_erase]
    tauto
  -- special triangles
  let Sp : Finset V → Prop := fun E => v ∈ E ∧ ∃ G ∈ U, v ∉ G ∧ E.erase v ⊆ G
  -- the edges opposite to `v` of the special triangles are connected
  have hconn₁ : ∀ g : V → Prop, (∀ E ∈ U, Sp E → ∀ p ∈ E.erase v, ∀ q ∈ E.erase v, g p → g q) →
      ∀ E₁ ∈ U, Sp E₁ → ∀ E₂ ∈ U, Sp E₂ → ∀ p ∈ E₁.erase v, ∀ q ∈ E₂.erase v, g p → g q := by
    rintro g hg E₁ hE₁ ⟨hv₁, G₁, hG₁, hw₁, h₁⟩ E₂ hE₂ ⟨hv₂, G₂, hG₂, hw₂, h₂⟩ p hp q hq h
    have hc : (G₁ ∪ G₂).card ≤ 6 := (card_union_le _ _).trans (by rw [hUc _ hG₁, hUc _ hG₂])
    have hvG : v ∉ G₁ ∪ G₂ := by simp [hw₁, hw₂]
    have hW := hsmallT (insert v (G₁ ∪ G₂)) ((card_insert_le _ _).trans (by omega))
    have hsub₁ : E₁ ⊆ insert v (G₁ ∪ G₂) := (insert_erase hv₁).symm.subset.trans
      (insert_subset_insert v (h₁.trans subset_union_left))
    have hsub₂ : E₂ ⊆ insert v (G₁ ∪ G₂) := (insert_erase hv₂).symm.subset.trans
      (insert_subset_insert v (h₂.trans subset_union_right))
    refine hW.prop_of_prop_special hWc ?_ (g := g)
      (fun E hE hvE ⟨G, hG, hwG, h⟩ => hg E (hWU hE) ⟨hvE, G, hWU hG, hwG, h⟩)
      (hWmem hE₁ hsub₁) hv₁ (hWmem hE₂ hsub₂) hv₂
      (hWmem hG₁ (subset_union_left.trans (subset_insert _ _))) hw₁
      (hWmem hG₂ (subset_union_right.trans (subset_insert _ _))) hw₂ h₁ h₂ hp hq h
    convert hsmallT (G₁ ∪ G₂) (by omega) using 1
    ext F
    rw [mem_filter, mem_triangles, mem_triangles]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(subset_insert_iff_of_notMem h3).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (subset_insert _ _), h2⟩, fun h => hvG (h1 h)⟩
  -- the edges opposite to `v` of all triangles at `v` are connected
  have hconn₂ : ∀ g : V → Prop, (∀ E ∈ U, v ∈ E → ∀ p ∈ E.erase v, ∀ q ∈ E.erase v, g p → g q) →
      ∀ E₁ ∈ U, v ∈ E₁ → ∀ E₂ ∈ U, v ∈ E₂ → ∀ p ∈ E₁.erase v, ∀ q ∈ E₂.erase v, g p → g q := by
    intro g hg E₁ hE₁ hv₁ E₂ hE₂ hv₂ p hp q hq h
    have hc : (E₁ ∪ E₂).card ≤ 7 := (card_union_le _ _).trans (by
      rw [hUc _ hE₁, hUc _ hE₂]
      omega)
    exact (hsmallT _ hc).prop_of_prop_link hWc (fun E hE => hg E (hWU hE))
      (hWmem hE₁ subset_union_left) hv₁ (hWmem hE₂ subset_union_right) hv₂ hp hq h
  -- a condition for attaching a triangle `{v, p, q}`
  have hattach : ∀ T' ⊆ U, ∀ F ∈ U, F ∉ T' → v ∈ F → (∃ p ∈ F.erase v, ∃ F₂ ∈ T', v ∈ F₂ ∧ p ∈ F₂) →
      (∀ G ∈ T', v ∉ G → ∃ H ∈ T', ∃ x ∈ F, x ∉ G ∧ ∀ y ∈ F, y ≠ x → y ∈ H) →
      Attachable T' F := by
    rintro T' hT' F hF hFT' hvF ⟨p, hp, F₂, hF₂, hvF₂, hpF₂⟩ h
    obtain ⟨hpv, hpF⟩ := mem_erase.mp hp
    refine ⟨⟨v, hvF⟩, fun G hG h => hFT' (hUeq G (hT' hG) F hF h ▸ hG), fun G hG => ?_⟩
    by_cases hvG : v ∈ G
    swap
    · exact h G hG hvG
    obtain ⟨q, hq⟩ := card_eq_one.mp (show ((F.erase v).erase p).card = 1 by
      rw [card_erase_of_mem hp, card_erase_of_mem hvF, hUc F hF])
    have hq' : q ∈ (F.erase v).erase p := hq ▸ mem_singleton_self q
    obtain ⟨hqp, hq'⟩ := mem_erase.mp hq'
    obtain ⟨hqv, hqF⟩ := mem_erase.mp hq'
    have hFpq : ∀ y ∈ F, y = v ∨ y = p ∨ y = q := fun y hy => by
      by_cases h1 : y = v
      · exact .inl h1
      by_cases h2 : y = p
      · exact .inr (.inl h2)
      have : y ∈ (F.erase v).erase p := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hy⟩⟩
      exact .inr (.inr (mem_singleton.mp (hq ▸ this)))
    by_cases hqG : q ∈ G
    · have hpG : p ∉ G := fun hpG => hFT' (hUeq F hF G (hT' hG) (fun y hy => by
        rcases hFpq y hy with rfl | rfl | rfl <;> assumption) ▸ hG)
      refine ⟨G, hG, p, hpF, hpG, fun y hy hyp => ?_⟩
      rcases hFpq y hy with rfl | rfl | rfl
      · exact hvG
      · exact absurd rfl hyp
      · exact hqG
    · refine ⟨F₂, hF₂, q, hqF, hqG, fun y hy hyq => ?_⟩
      rcases hFpq y hy with rfl | rfl | rfl
      · exact hvF₂
      · exact hpF₂
      · exact absurd rfl hyq
  classical
  -- the second group
  have hT₂ : ShellableFamily (U.filter fun F => v ∉ F ∨ Sp F) := by
    refine hT₁.extend (fun F hF => mem_filter.mpr ⟨(mem_filter.mp hF).1,
      .inl (mem_filter.mp hF).2⟩) fun T' h1 h2 => ?_
    have hT'U : T' ⊆ U := h2.subset.trans (filter_subset _ _)
    have hrest : ∀ F ∈ U.filter (fun F => v ∉ F ∨ Sp F), F ∉ T' → F ∈ U ∧ Sp F := by
      intro F hF hFT'
      obtain ⟨hF, h⟩ := mem_filter.mp hF
      exact ⟨hF, h.resolve_left fun hv => hFT' (h1 (mem_filter.mpr ⟨hF, hv⟩))⟩
    have hSpA : ∀ F, Sp F → ∀ G ∈ T', v ∉ G →
        ∃ H ∈ T', ∃ x ∈ F, x ∉ G ∧ ∀ y ∈ F, y ≠ x → y ∈ H := by
      rintro F ⟨hvF, G₀, hG₀, hv₀, hsub⟩ G - hvG
      exact ⟨G₀, h1 (mem_filter.mpr ⟨hG₀, hv₀⟩), v, hvF, hvG, fun y hy hyv =>
        hsub (mem_erase.mpr ⟨hyv, hy⟩)⟩
    obtain ⟨F, hF, hFT'⟩ := exists_of_ssubset h2
    obtain ⟨hFU, hFS⟩ := hrest F hF hFT'
    by_cases hvT : ∃ F₁ ∈ T', v ∈ F₁
    swap
    · push Not at hvT
      exact ⟨F, hF, ⟨v, hFS.1⟩, fun G hG h => hFT' (hUeq G (hT'U hG) F hFU h ▸ hG),
        fun G hG => hSpA F hFS G hG (hvT G hG)⟩
    obtain ⟨F₁, hF₁, hv₁⟩ := hvT
    let g : V → Prop := fun p => ∃ F₂ ∈ T', v ∈ F₂ ∧ p ∈ F₂
    obtain ⟨E, hE, hET', p, hp, hgp⟩ : ∃ E ∈ U.filter (fun F => v ∉ F ∨ Sp F), E ∉ T' ∧
        ∃ p ∈ E.erase v, g p := by
      by_contra hcon
      push Not at hcon
      obtain ⟨q, hq⟩ : (F.erase v).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem hFS.1, hUc F hFU]
        omega)
      obtain ⟨p, hp⟩ : (F₁.erase v).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem hv₁, hUc F₁ (hT'U hF₁)]
        omega)
      refine hcon F hF hFT' q hq (hconn₁ g (fun E hE hES p hp q hq hgp => ?_) F₁ (hT'U hF₁)
        ((mem_filter.mp (h2.subset hF₁)).2.resolve_left (not_not.mpr hv₁)) F hFU hFS p hp q hq
          ⟨F₁, hF₁, hv₁, mem_of_mem_erase hp⟩)
      by_cases hET : E ∈ T'
      · exact ⟨E, hET, hES.1, mem_of_mem_erase hq⟩
      · exact (hcon E (mem_filter.mpr ⟨hE, .inr hES⟩) hET p hp hgp).elim
    obtain ⟨hEU, hES⟩ := hrest E hE hET'
    exact ⟨E, hE, hattach T' hT'U E hEU hET' hES.1 ⟨p, hp, hgp⟩ (hSpA E hES)⟩
  -- the third group
  refine hT₂.extend (filter_subset _ _) fun T' h1 h2 => ?_
  have hT'U : T' ⊆ U := h2.subset
  have hrest : ∀ F ∈ U, F ∉ T' → v ∈ F ∧ ¬ Sp F := by
    intro F hF hFT'
    refine ⟨?_, fun h => hFT' (h1 (mem_filter.mpr ⟨hF, .inr h⟩))⟩
    by_contra h
    exact hFT' (h1 (mem_filter.mpr ⟨hF, .inl h⟩))
  obtain ⟨F, hF, hFT'⟩ := exists_of_ssubset h2
  rcases T'.eq_empty_or_nonempty with rfl | ⟨G, hG⟩
  · exact ⟨F, hF, attachable_empty ⟨v, (hrest F hF hFT').1⟩⟩
  obtain ⟨F₁, hF₁, hv₁⟩ : ∃ F₁ ∈ T', v ∈ F₁ := by
    by_cases hvG : v ∈ G
    · exact ⟨G, hG, hvG⟩
    have hc : (F₀ ∪ G).card ≤ 7 := (card_union_le _ _).trans (by
      rw [hUc _ hF₀, hUc _ (hT'U hG)]
      omega)
    obtain ⟨E, hE, hvE, G', hG', hvG', hsub⟩ := (hsmallT _ hc).exists_erase_subset hWc (v := v)
      ⟨F₀, hWmem hF₀ subset_union_left, hv₀⟩ ⟨G, hWmem (hT'U hG) subset_union_right, hvG⟩
    exact ⟨E, h1 (mem_filter.mpr ⟨hWU hE, .inr ⟨hvE, G', hWU hG', hvG', hsub⟩⟩), hvE⟩
  let g : V → Prop := fun p => ∃ F₂ ∈ T', v ∈ F₂ ∧ p ∈ F₂
  obtain ⟨E, hE, hET', p, hp, hgp⟩ : ∃ E ∈ U, E ∉ T' ∧ ∃ p ∈ E.erase v, g p := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq⟩ : (F.erase v).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem (hrest F hF hFT').1, hUc F hF]
      omega)
    obtain ⟨p, hp⟩ : (F₁.erase v).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem hv₁, hUc F₁ (hT'U hF₁)]
      omega)
    refine hcon F hF hFT' q hq (hconn₂ g (fun E hE hvE p hp q hq hgp => ?_) F₁ (hT'U hF₁) hv₁ F hF
      (hrest F hF hFT').1 p hp q hq ⟨F₁, hF₁, hv₁, mem_of_mem_erase hp⟩)
    by_cases hET : E ∈ T'
    · exact ⟨E, hET, hvE, mem_of_mem_erase hq⟩
    · exact (hcon E hE hET p hp hgp).elim
  obtain ⟨hvE, hES⟩ := hrest E hE hET'
  refine ⟨E, hE, hattach T' hT'U E hE hET' hvE ⟨p, hp, hgp⟩ fun G hG hvG => ?_⟩
  obtain ⟨F₂, hF₂, hvF₂, hpF₂⟩ := hgp
  obtain ⟨hpv, hpE⟩ := mem_erase.mp hp
  obtain ⟨q, hq⟩ := card_eq_one.mp (show ((E.erase v).erase p).card = 1 by
    rw [card_erase_of_mem hp, card_erase_of_mem hvE, hUc E hE])
  have hq' : q ∈ (E.erase v).erase p := hq ▸ mem_singleton_self q
  obtain ⟨hqp, hq'⟩ := mem_erase.mp hq'
  obtain ⟨hqv, hqE⟩ := mem_erase.mp hq'
  have hEpq : ∀ y ∈ E, y = v ∨ y = p ∨ y = q := fun y hy => by
    by_cases h1 : y = v
    · exact .inl h1
    by_cases h2 : y = p
    · exact .inr (.inl h2)
    have : y ∈ (E.erase v).erase p := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hy⟩⟩
    exact .inr (.inr (mem_singleton.mp (hq ▸ this)))
  by_cases hqG : q ∈ G
  swap
  · refine ⟨F₂, hF₂, q, hqE, hqG, fun y hy hyq => ?_⟩
    rcases hEpq y hy with rfl | rfl | rfl
    · exact hvF₂
    · exact hpF₂
    · exact absurd rfl hyq
  have hpG : p ∉ G := fun hpG => hES ⟨hvE, G, hT'U hG, hvG, fun y hy => by
    obtain ⟨hyv, hy⟩ := mem_erase.mp hy
    rcases hEpq y hy with rfl | rfl | rfl
    · exact absurd rfl hyv
    · exact hpG
    · exact hqG⟩
  -- a triangle `{v, q, s}` with `s ∈ G`
  have hc : (E ∪ G).card ≤ 7 := (card_union_le _ _).trans (by
    rw [hUc _ hE, hUc _ (hT'U hG)]
    omega)
  obtain ⟨H, hH, hqH, s, hs, hsG, t, ht, htG⟩ : ∃ H ∈ triangles K (E ∪ G), q ∈ H ∧
      ∃ s ∈ H.erase q, s ∈ G ∧ ∃ t ∈ H.erase q, t ∉ G := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs⟩ : (G.erase q).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem hqG, hUc G (hT'U hG)]
      omega)
    refine hvG ((hsmallT _ hc).prop_of_prop_link hWc (v := q) (g := (· ∈ G))
      (fun H hH hqH p hp q hq hpG => hcon H hH hqH p hp hpG q hq)
      (hWmem (hT'U hG) subset_union_right) hqG (hWmem hE subset_union_left) hqE hs
      (mem_erase.mpr ⟨hqv.symm, hvE⟩) (mem_of_mem_erase hs))
  obtain ⟨hsq, hsH⟩ := mem_erase.mp hs
  obtain ⟨htq, htH⟩ := mem_erase.mp ht
  have hst : s ≠ t := fun e => htG (e ▸ hsG)
  have hHeq : H = {q, s, t} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset hqH (insert_subset hsH (singleton_subset_iff.mpr htH))
    · rw [hWc H hH, card_eq_three.mpr ⟨q, s, t, hsq.symm, htq.symm, hst, rfl⟩]
  have htE : t ∈ E := (mem_union.mp ((mem_triangles.mp hH).1 htH)).resolve_right htG
  rcases hEpq t htE with rfl | rfl | rfl
  · refine ⟨H, h1 (mem_filter.mpr ⟨hWU hH, .inr ⟨htH, G, hT'U hG, hvG, fun y hy => ?_⟩⟩), p, hpE,
      hpG, fun y hy hyp => ?_⟩
    · obtain ⟨hyt, hy⟩ := mem_erase.mp hy
      rw [hHeq, mem_insert, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hqG
      · exact hsG
      · exact absurd rfl hyt
    · rcases hEpq y hy with rfl | rfl | rfl
      · exact htH
      · exact absurd rfl hyp
      · exact hqH
  · refine (hES ⟨hvE, H, hWU hH, fun hvH => ?_, fun y hy => ?_⟩).elim
    · rw [hHeq, mem_insert, mem_insert, mem_singleton] at hvH
      rcases hvH with e | e | e
      · exact hqv e.symm
      · exact hvG (e ▸ hsG)
      · exact hpv e.symm
    · obtain ⟨hyv, hy⟩ := mem_erase.mp hy
      rcases hEpq y hy with rfl | rfl | rfl
      · exact absurd rfl hyv
      · exact htH
      · exact hqH
  · exact absurd rfl htq

/-- **Theorem 3 of arXiv:math/9707216** (M. L. Wachs). An obstruction to shellability of dimension
two has at most seven vertices. -/
theorem IsObstruction.ncard_vertices_le (hK : IsObstruction K) (hd : dimension K = 2) :
    K.vertices.ncard ≤ 7 := by
  by_contra h
  exact hK.not_shellable (isNonpureShellable_of_eight_le hK.finite_vertices
    (dimension_eq_iff (d := 2).mp (by exact_mod_cast hd)).1 (by omega) (isObstruction_iff.mp hK).2)

/-- **Corollary 4 of arXiv:math/9707216** (M. L. Wachs). A finite simplicial complex of dimension
two that is not shellable has a nonshellable induced subcomplex with `n` vertices, where
`4 ≤ n ≤ 7`. -/
theorem exists_not_isNonpureShellable_restrict (hfin : K.vertices.Finite) (hd : dimension K = 2)
    (hK : ¬ IsNonpureShellable K) : ∃ S ⊆ K.vertices, 4 ≤ S.ncard ∧ S.ncard ≤ 7 ∧
      ¬ IsNonpureShellable (K.restrict S) := by
  obtain ⟨S, hS, hob, hv⟩ := exists_isObstruction hfin hK
  have hdim := (dimension_eq_iff (d := 2).mp (by exact_mod_cast hd)).1
  refine ⟨S, hS, ?_, ?_, fun h => hob.not_shellable
    (isNonpureShellable_restrict_iff_subcomplexOn.mp h)⟩
  · by_contra h
    exact hob.not_shellable (isNonpureShellable_of_ncard_le_three hob.finite_vertices
      (by rw [hv]; omega))
  · by_contra h
    exact hob.not_shellable (isNonpureShellable_of_eight_le hob.finite_vertices
      (fun σ hσ => hdim σ hσ.1) (by rw [hv]; omega) (isObstruction_iff.mp hob).2)

end TopComb.ShellabilityObstructions

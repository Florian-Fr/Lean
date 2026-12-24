module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spaces whose double covers are trivial

A double cover `E → S` of an open subset `S` of a space `X`, together with a bijection
`E ≅ S × ℤ₂` over `S` (no continuity required), is described by a function
`t : X → X → ZMod 2`: near the point `(x, a)` of `E` the sheet through it is
`y ↦ (y, a + t x y - t x x)`. The sheets fit together when, for `y` near `x` and `z` near `y`, the
sheets through `x` and through `y` differ by a constant (`Cech.IsSheetData`); the cover is trivial
when it has a section, that is a function `m` with `t x y + m y` constant for `y` near `x`
(`Cech.IsSheetSection`).

* `Cech.TrivialDoubleCoversOn S`: every double cover of the open set `S`, in this description, has
  a section. For a paracompact Hausdorff space this is `Ȟ¹(X; ℤ₂) = 0`
  (`TopComb.Cech.DoubleCoverCohomology`).
* `Cech.TrivialDoubleCoversOn.of_extension`: let `O ⊆ W` be open sets such that every point of `W`
  has arbitrarily small open neighbourhoods `V` with `V ∩ O` connected and without nontrivial
  double covers. If the double covers of `W` are trivial, so are those of `O`.
* `Cech.TrivialDoubleCoversOn.of_isOpenQuotientMap`: descent along open quotient maps with
  connected fibres.
* `Cech.TrivialDoubleCoversOn.union`: a union of two open sets with connected intersection.
* `Cech.TrivialDoubleCoversOn.image`, `Cech.TrivialDoubleCoversOn.of_image`: transfer along open
  embeddings.
-/

open Set Filter Topology

namespace TopComb.Cech

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Sheets of a double cover** of an open set `S`, in the coordinates of a (not necessarily
continuous) trivialisation: `y ↦ t x y` is the sheet through `x`, defined for `y` near `x`; for
`y` near `x`, the sheets through `x` and `y` differ by a constant near `y`. -/
def IsSheetData (S : Set X) (t : X → X → ZMod 2) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y

/-- **Sections of a double cover** over `S`: `t x y + m y` is constant for `y` near `x`. -/
def IsSheetSection (S : Set X) (t : X → X → ZMod 2) (m : X → ZMod 2) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, t x y + m y = t x x + m x

/-- **Open sets without nontrivial double covers**: every double cover of `S` has a section. -/
def TrivialDoubleCoversOn (S : Set X) : Prop :=
  ∀ t : X → X → ZMod 2, IsSheetData S t → ∃ m, IsSheetSection S t m

theorem IsSheetData.mono {S S' : Set X} {t : X → X → ZMod 2} (h : IsSheetData S t)
    (hS : S' ⊆ S) : IsSheetData S' t := fun x hx => h x (hS hx)

/-- Two sections over an open set differ by a locally constant function. -/
theorem IsSheetSection.eventually_sub_eq {S S' : Set X} {t : X → X → ZMod 2}
    {m m' : X → ZMod 2} (h : IsSheetSection S t m) (h' : IsSheetSection S' t m') {x : X}
    (hx : x ∈ S) (hx' : x ∈ S') : ∀ᶠ y in 𝓝 x, m y - m' y = m x - m' x := by
  filter_upwards [h x hx, h' x hx'] with y hy hy'
  linear_combination hy - hy'

/-- A function that is locally constant on a preconnected set is constant on it. -/
theorem eq_of_eventually_eq {A : Type*} {S : Set X} (hS : IsPreconnected S) {f : X → A}
    (hf : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, f y = f x) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f y = f x := by
  let τ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hc : ContinuousOn f S := fun z hz => by
    rw [ContinuousWithinAt, nhds_discrete A, tendsto_pure]
    exact hf z hz
  exact IsPreconnected.subsingleton (hS.image f hc) ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩

/-- **Extension of double covers**: let `O ⊆ W` be open sets, and let every point of `W` have
arbitrarily small open neighbourhoods `V` such that `V ∩ O` is connected and has no nontrivial
double covers. If the double covers of `W` are trivial, so are those of `O`: a double cover of `O`
is trivial on the sets `V ∩ O`, and its sections over them differ by constants near every point of
`W`, which describe a double cover of `W`. -/
theorem TrivialDoubleCoversOn.of_extension {O W : Set X} (hO : IsOpen O)
    (hWo : IsOpen W) (hOW : O ⊆ W)
    (hloc : ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ O) ∧
      TrivialDoubleCoversOn (V ∩ O))
    (hW : TrivialDoubleCoversOn W) : TrivialDoubleCoversOn O := by
  classical
  intro t ht
  have h1 : ∀ x : X, ∃ V : Set X, ∃ m : X → ZMod 2, x ∈ W →
      IsOpen V ∧ x ∈ V ∧ IsSheetSection (V ∩ O) t m := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨V, hV, hxV, -, -, hT⟩ := hloc x hx univ univ_mem
      obtain ⟨m, hm⟩ := hT t (ht.mono inter_subset_right)
      exact ⟨V, m, fun _ => ⟨hV, hxV, hm⟩⟩
    · exact ⟨univ, 0, fun h => absurd h hx⟩
  choose V m h1 using h1
  have hne : ∀ x ∈ W, (𝓝[O] x).NeBot := fun x hx => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun N hN => ?_)
    obtain ⟨V', -, -, hV'N, hc, -⟩ := hloc x hx N hN
    exact hc.nonempty.mono (inter_subset_inter_left _ hV'N)
  -- two local sections differ by a constant near every point of `W`
  have h2 : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, z ∈ V x → z ∈ V y →
      ∃ c, ∀ᶠ w in 𝓝 z, ∀ᶠ q in 𝓝[O] w, m x q - m y q = c := by
    intro x hx y hy z hz hzx hzy
    obtain ⟨V', hV', hzV', hsub, hc, -⟩ := hloc z hz (V x ∩ V y)
      (inter_mem ((h1 x hx).1.mem_nhds hzx) ((h1 y hy).1.mem_nhds hzy))
    obtain ⟨q₀, hq₀⟩ := hc.nonempty
    refine ⟨m x q₀ - m y q₀, ?_⟩
    filter_upwards [hV'.mem_nhds hzV'] with w hw
    filter_upwards [inter_mem_nhdsWithin O (hV'.mem_nhds hw)] with q hq
    refine eq_of_eventually_eq hc.isPreconnected (f := fun q => m x q - m y q) (fun p hp => ?_)
      hq₀ ⟨hq.2, hq.1⟩
    exact eventually_nhdsWithin_of_eventually_nhds <|
      (h1 x hx).2.2.eventually_sub_eq (h1 y hy).2.2 ⟨(hsub hp.1).1, hp.2⟩
      ⟨(hsub hp.1).2, hp.2⟩
  let s : X → X → ZMod 2 := fun x y =>
    if h : ∃ c, ∀ᶠ q in 𝓝[O] y, m x q - m y q = c then h.choose else 0
  have hs : ∀ x ∈ W, ∀ y ∈ W, y ∈ V x → ∀ᶠ q in 𝓝[O] y, m x q - m y q = s x y := by
    intro x hx y hy hyx
    obtain ⟨c, hc⟩ := h2 x hx y hy y hy hyx (h1 y hy).2.1
    have h : ∃ c, ∀ᶠ q in 𝓝[O] y, m x q - m y q = c := ⟨c, hc.self_of_nhds⟩
    simp only [s, dite_eq_left h]
    exact h.choose_spec
  have hsW : IsSheetData W s := by
    intro x hx
    filter_upwards [(h1 x hx).1.mem_nhds (h1 x hx).2.1, hWo.mem_nhds hx] with y hyx hy
    obtain ⟨c, hc⟩ := h2 x hx y hy y hy hyx (h1 y hy).2.1
    have key : ∀ᶠ z in 𝓝 y, s x z - s y z = c := by
      filter_upwards [hc, (h1 x hx).1.mem_nhds hyx, (h1 y hy).1.mem_nhds (h1 y hy).2.1,
        hWo.mem_nhds hy] with z hz hzx hzy hzW
      have := hne z hzW
      obtain ⟨q, hq, hqx, hqy⟩ :=
        (hz.and ((hs x hx z hzW hzx).and (hs y hy z hzW hzy))).exists
      rw [← hqx, ← hqy, ← hq]
      ring
    filter_upwards [key] with z hz
    rw [hz, key.self_of_nhds]
  obtain ⟨k, hk⟩ := hW s hsW
  refine ⟨fun q => m q q - k q, fun x hxO => ?_⟩
  have hx := hOW hxO
  have hsO : ∀ y ∈ O, y ∈ V x → m x y - m y y = s x y := fun y hy hyx =>
    (hs x hx y (hOW hy) hyx).self_of_nhdsWithin hy
  filter_upwards [(h1 x hx).2.2 x ⟨(h1 x hx).2.1, hxO⟩, hk x hx,
    (h1 x hx).1.mem_nhds (h1 x hx).2.1, hO.mem_nhds hxO] with y h3 h4 hyx hyO
  have h5 := hsO y hyO hyx
  have h6 := hsO x hxO (h1 x hx).2.1
  linear_combination h3 - h4 - h5 + h6

/-- **Double covers of a union**: if `A`, `B` are open sets without nontrivial double covers and
`A ∩ B` is preconnected, then `A ∪ B` has no nontrivial double covers. -/
theorem TrivialDoubleCoversOn.union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : IsPreconnected (A ∩ B)) (hTA : TrivialDoubleCoversOn A)
    (hTB : TrivialDoubleCoversOn B) : TrivialDoubleCoversOn (A ∪ B) := by
  classical
  intro t ht
  obtain ⟨a, ha⟩ := hTA t (ht.mono subset_union_left)
  obtain ⟨b, hb⟩ := hTB t (ht.mono subset_union_right)
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ A ∩ B, a x - b x = c := by
    rcases (A ∩ B).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => by simp [h] at hx⟩
    · exact ⟨a x₀ - b x₀, fun x hx => eq_of_eventually_eq hAB (f := fun x => a x - b x)
        (fun y hy => eventually_nhdsWithin_of_eventually_nhds
          (ha.eventually_sub_eq hb hy.1 hy.2)) hx₀ hx⟩
  have hmA : ∀ x ∈ A, (if x ∈ A then a x else b x + c) = a x := fun x hx => ite_eq_left hx
  have hmB : ∀ x ∈ B, (if x ∈ A then a x else b x + c) = b x + c := fun x hx => by
    split_ifs with h
    · rw [← hc x ⟨h, hx⟩]; ring
    · rfl
  refine ⟨fun x => if x ∈ A then a x else b x + c, ?_⟩
  rintro x (hx | hx)
  · filter_upwards [ha x hx, hA.mem_nhds hx] with y hy hyA
    simp only [hmA _ hx, hmA _ hyA, hy]
  · filter_upwards [hb x hx, hB.mem_nhds hx] with y hy hyB
    simp only [hmB _ hx, hmB _ hyB]
    linear_combination hy

/-- **Descent of trivial double covers**: let `f : X → Y` be an open quotient map with
preconnected fibres over `S`. If the double covers of `f⁻¹(S)` are trivial, so are those of `S`:
a section of the pulled back cover is constant on the fibres. -/
theorem TrivialDoubleCoversOn.of_isOpenQuotientMap {f : X → Y} (hf : IsOpenQuotientMap f)
    {S : Set Y} (hS : IsOpen S)
    (hfib : ∀ y ∈ S, IsPreconnected (f ⁻¹' {y}))
    (h : TrivialDoubleCoversOn (f ⁻¹' S)) : TrivialDoubleCoversOn S := by
  intro t ht
  obtain ⟨m, hm⟩ := h (fun x x' => t (f x) (f x')) fun x hx => by
    have h1 := hf.continuous.continuousAt.eventually (ht (f x) hx)
    filter_upwards [h1] with y hy
    exact hf.continuous.continuousAt.eventually hy
  obtain ⟨s, hs⟩ := hf.surjective.hasRightInverse
  have hconst : ∀ x, f x ∈ S → m (s (f x)) = m x := fun x hx =>
    eq_of_eventually_eq (hfib _ hx) (fun y (hy : f y = f x) => by
      have hyS : y ∈ f ⁻¹' S := by rw [mem_preimage, hy]; exact hx
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hm y hyS),
        self_mem_nhdsWithin] with z hz (hzx : f z = f x)
      rw [hzx, hy] at hz
      exact add_left_cancel hz) rfl (hs (f x))
  refine ⟨fun y => m (s y), fun y hy => ?_⟩
  have hsy : f (s y) = y := hs y
  have h1 := hm (s y) (by rw [mem_preimage, hsy]; exact hy)
  have h2 := hf.isOpenMap.image_mem_nhds h1
  rw [hsy] at h2
  filter_upwards [h2, hS.mem_nhds hy] with z hz hzS
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' : t (f (s y)) (f x) + m x = t (f (s y)) (f (s y)) + m (s y) := hx
  rw [hconst x hzS]
  rwa [hsy] at hx'

/-- **Transfer to a larger space**: for an open embedding `e : X → Y`, trivial double covers of an
open set `S` of `X` give trivial double covers of `e(S)`. -/
theorem TrivialDoubleCoversOn.image {e : X → Y} (he : IsOpenEmbedding e) {S : Set X}
    (h : TrivialDoubleCoversOn S) : TrivialDoubleCoversOn (e '' S) := by
  intro t ht
  obtain ⟨m, hm⟩ := h (fun x x' => t (e x) (e x')) fun x hx => by
    filter_upwards [he.continuous.continuousAt.eventually (ht (e x) ⟨x, hx, rfl⟩)] with y hy
    exact he.continuous.continuousAt.eventually hy
  refine ⟨Function.extend e m 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← he.map_nhds_eq, eventually_map]
  filter_upwards [hm x hx] with y hy
  rw [he.injective.extend_apply, he.injective.extend_apply, hy]

/-- **Transfer to a smaller space**: for an open embedding `e : X → Y`, trivial double covers of
`e(S)` give trivial double covers of `S`. -/
theorem TrivialDoubleCoversOn.of_image {e : X → Y} (he : IsOpenEmbedding e) {S : Set X}
    (h : TrivialDoubleCoversOn (e '' S)) : TrivialDoubleCoversOn S := by
  classical
  intro t ht
  by_cases hne : S.Nonempty
  swap
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  have : Nonempty X := hne.to_type
  have hinv : ∀ x, Function.invFun e (e x) = x := Function.leftInverse_invFun he.injective
  obtain ⟨m, hm⟩ := h (fun y y' => t (Function.invFun e y) (Function.invFun e y')) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [← he.map_nhds_eq, eventually_map]
    filter_upwards [ht x hx] with y hy
    rw [← he.map_nhds_eq, eventually_map]
    filter_upwards [hy] with z hz
    simpa only [hinv] using hz)
  refine ⟨fun x => m (e x), fun x hx => ?_⟩
  have := he.continuous.continuousAt.eventually (hm (e x) ⟨x, hx, rfl⟩)
  filter_upwards [this] with y hy
  simpa only [hinv] using hy

end TopComb.Cech

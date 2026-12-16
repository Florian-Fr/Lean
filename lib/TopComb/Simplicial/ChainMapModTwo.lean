module

public import TopComb.Simplicial.Homology.SetChains
public import TopComb.Simplicial.OrientedChains

/-!
# Chain maps of vertex maps with coefficients `ℤ/2`

For linearly ordered vertex types, a vertex map `f : α → β` sends a face `s` to the face
`f(s)` when `f` is injective on `s`, and to `0` otherwise ("flattened" simplices contribute
nothing). Extended linearly to the set-indexed chains `TopComb.SetChain` with coefficients
`ℤ/2`, this is `TopComb.SetChain.pushTwo f`, the chain map `f#` of J. Matoušek,
*Using the Borsuk–Ulam Theorem*, Section 2.4.

* `bdFace_zmodTwo`: mod 2 the boundary of a face is the sum of its facets;
* `bd_pushTwo`: `∂ f# = f# ∂`, for every vertex map;
* `pushTwo_comp`: `(g ∘ f)# = g# f#`, and `pushTwo_congr`: `f#` only depends on `f` on the
  vertices of the faces of a chain;
* `pushTwo_apply`: the coefficient of `f# c` at `t` is the sum of the coefficients of `c` at
  the faces `s` with `f(s) = t` and `#s = #t`;
* `pushTwo_eq_chainMap`: `f#` is the signed chain map `TopComb.SetChain.chainMap (ZMod 2) f` of
  `Simplicial/OrientedChains.lean`, whose signs are all `1` mod 2. That file proves
  `∂ f# = f# ∂` for injective `f`; `bd_pushTwo` is the case of any `f` mod 2.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

theorem sgn_zmodTwo (s : Finset α) (v : α) : sgn (ZMod 2) s v = 1 := by
  unfold sgn
  rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]

/-- Mod 2 the boundary of a face is the sum of its facets. -/
theorem bdFace_zmodTwo (s : Finset α) :
    bdFace (ZMod 2) s = ∑ v ∈ s, single (s.erase v) 1 := by
  simp [bdFace, sgn_zmodTwo]

/-- The image of a face, or `0` if the map is not injective on it. -/
def pushFace (f : α → β) (s : Finset α) : Finset β →₀ ZMod 2 :=
  if Set.InjOn f s then single (s.image f) 1 else 0

omit [LinearOrder α] in
theorem pushFace_of_injOn {f : α → β} {s : Finset α} (hf : Set.InjOn f ↑s) :
    pushFace f s = single (s.image f) 1 := by
  simp [pushFace, hf]

omit [LinearOrder α] in
theorem pushFace_of_not_injOn {f : α → β} {s : Finset α} (hf : ¬ Set.InjOn f ↑s) :
    pushFace f s = 0 := by
  simp [pushFace, hf]

/-- The chain map `f#` of a vertex map, with coefficients `ℤ/2`. -/
def pushTwo (f : α → β) : (Finset α →₀ ZMod 2) →ₗ[ZMod 2] (Finset β →₀ ZMod 2) :=
  linearCombination (ZMod 2) (pushFace f)

omit [LinearOrder α] in
theorem pushTwo_single (f : α → β) (s : Finset α) (a : ZMod 2) :
    pushTwo f (single s a) = a • pushFace f s := by
  simp [pushTwo]

omit [LinearOrder β] in
/-- Swapping two vertices with the same image preserves injectivity on the rest. -/
private theorem injOn_erase_of_eq {f : α → β} {s : Finset α} {a b : α} (hb : b ∈ s)
    (hab : a ≠ b) (hf : f a = f b) (h : Set.InjOn f ↑(s.erase a)) :
    Set.InjOn f ↑(s.erase b) := by
  -- the map `x ↦ if x = a then b else x` sends `s.erase b` into `s.erase a`
  let g : α → α := fun x => if x = a then b else x
  have hfg : ∀ x, f (g x) = f x := fun x => by
    by_cases hx : x = a
    · simp [g, hx, hf]
    · simp [g, hx]
  have hg : ∀ x ∈ s.erase b, g x ∈ s.erase a := fun x hx => by
    obtain ⟨hxb, hxs⟩ := Finset.mem_erase.1 hx
    by_cases hxa : x = a
    · simp only [g, hxa, ite_true]
      exact Finset.mem_erase.2 ⟨hab.symm, hb⟩
    · simp only [g, hxa, ite_false]
      exact Finset.mem_erase.2 ⟨hxa, hxs⟩
  intro x hx y hy hxy
  have := h (hg x hx) (hg y hy) (by rw [hfg, hfg, hxy])
  have hxb := (Finset.mem_erase.1 hx).1
  have hyb := (Finset.mem_erase.1 hy).1
  by_cases hxa : x = a <;> by_cases hya : y = a <;> simp_all [g]

private theorem image_erase_of_injOn {f : α → β} {s : Finset α} (hf : Set.InjOn f ↑s)
    {v : α} (hv : v ∈ s) : (s.erase v).image f = (s.image f).erase (f v) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxv, hxs⟩, rfl⟩
    exact ⟨fun h => hxv (hf hxs hv h), x, hxs, rfl⟩
  · rintro ⟨hw, x, hxs, rfl⟩
    exact ⟨x, ⟨fun h => hw (h ▸ rfl), hxs⟩, rfl⟩

/-- `∂ f#(s) = f#(∂ s)` for a single face. -/
theorem bd_pushFace (f : α → β) (s : Finset α) :
    bd (ZMod 2) (pushFace f s) = pushTwo f (bdFace (ZMod 2) s) := by
  rw [bdFace_zmodTwo, map_sum]
  simp only [pushTwo_single, one_smul]
  by_cases hf : Set.InjOn f ↑s
  · rw [pushFace_of_injOn hf, bd_single_one, bdFace_zmodTwo, Finset.sum_image hf]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [pushFace_of_injOn (hf.mono (by simp)), image_erase_of_injOn hf hv]
  · rw [pushFace_of_not_injOn hf, map_zero]
    obtain ⟨a, ha, b, hb, hfab, hab⟩ : ∃ a ∈ s, ∃ b ∈ s, f a = f b ∧ a ≠ b := by
      simp only [Set.InjOn, not_forall] at hf
      obtain ⟨a, ha, b, hb, hfab, hab⟩ := hf
      exact ⟨a, ha, b, hb, hfab, hab⟩
    -- only the facets `s ∖ a` and `s ∖ b` can be mapped injectively
    have hzero : ∀ v ∈ s, v ∉ ({a, b} : Finset α) → pushFace f (s.erase v) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      refine pushFace_of_not_injOn fun hinj => ?_
      exact hab (hinj (by simp [ha, Ne.symm hv.1]) (by simp [hb, Ne.symm hv.2]) hfab)
    rw [← Finset.sum_subset (by simp [Finset.insert_subset_iff, ha, hb]) hzero,
      Finset.sum_pair hab]
    have himg : (s.erase a).image f = (s.erase b).image f := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, ⟨hxa, hxs⟩, rfl⟩
        by_cases hxb : x = b
        · exact ⟨a, ⟨hab, ha⟩, hxb ▸ hfab⟩
        · exact ⟨x, ⟨hxb, hxs⟩, rfl⟩
      · rintro ⟨x, ⟨hxb, hxs⟩, rfl⟩
        by_cases hxa : x = a
        · exact ⟨b, ⟨hab.symm, hb⟩, hxa ▸ hfab.symm⟩
        · exact ⟨x, ⟨hxa, hxs⟩, rfl⟩
    have hinj : Set.InjOn f ↑(s.erase a) ↔ Set.InjOn f ↑(s.erase b) :=
      ⟨injOn_erase_of_eq hb hab hfab, injOn_erase_of_eq ha hab.symm hfab.symm⟩
    by_cases hb' : Set.InjOn f ↑(s.erase b)
    · rw [pushFace_of_injOn (hinj.2 hb'), pushFace_of_injOn hb', himg, ← two_smul (ZMod 2),
        show (2 : ZMod 2) = 0 from rfl, zero_smul]
    · rw [pushFace_of_not_injOn (mt hinj.1 hb'), pushFace_of_not_injOn hb', add_zero]

/-- **`∂ f# = f# ∂`.** -/
theorem bd_pushTwo (f : α → β) (c : Finset α →₀ ZMod 2) :
    bd (ZMod 2) (pushTwo f c) = pushTwo f (bd (ZMod 2) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s a =>
    rw [pushTwo_single, bd_single, map_smul, map_smul, bd_pushFace]

omit [LinearOrder α] in
/-- `(g ∘ f)# = g# f#`. -/
theorem pushTwo_comp (f : α → β) (g : β → γ) (c : Finset α →₀ ZMod 2) :
    pushTwo g (pushTwo f c) = pushTwo (g ∘ f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single s a =>
    rw [pushTwo_single, pushTwo_single, map_smul]
    congr 1
    by_cases hf : Set.InjOn f ↑s
    · rw [pushFace_of_injOn hf, pushTwo_single, one_smul]
      by_cases hg : Set.InjOn g ↑(s.image f)
      · rw [pushFace_of_injOn hg, pushFace_of_injOn (hg.comp hf fun x hx =>
          Finset.mem_coe.2 (Finset.mem_image_of_mem f hx)),
          Finset.image_image]
      · rw [pushFace_of_not_injOn hg, pushFace_of_not_injOn fun h => hg (by
          simpa using h.image_of_comp)]
    · rw [pushFace_of_not_injOn hf, map_zero, pushFace_of_not_injOn fun h => hf h.of_comp]

omit [LinearOrder α] in
/-- `f#` depends only on the values of `f` on the vertices of the faces of the chain. -/
theorem pushTwo_congr {f f' : α → β} {c : Finset α →₀ ZMod 2}
    (h : ∀ s, c s ≠ 0 → ∀ v ∈ s, f v = f' v) : pushTwo f c = pushTwo f' c := by
  rw [pushTwo, pushTwo, linearCombination_apply, linearCombination_apply]
  refine Finsupp.sum_congr fun s hs => ?_
  have hs' : ∀ v ∈ s, f v = f' v := h s (Finsupp.mem_support_iff.1 hs)
  have himg : s.image f = s.image f' := Finset.image_congr fun v hv => hs' v hv
  have hinj : Set.InjOn f ↑s ↔ Set.InjOn f' ↑s := ⟨fun hi => hi.congr fun v hv => hs' v hv,
    fun hi => hi.congr fun v hv => (hs' v hv).symm⟩
  by_cases hi : Set.InjOn f ↑s
  · rw [pushFace_of_injOn hi, pushFace_of_injOn (hinj.1 hi), himg]
  · rw [pushFace_of_not_injOn hi, pushFace_of_not_injOn (mt hinj.2 hi)]

omit [LinearOrder α] in
/-- The coefficient of `f# c` at `t`: the sum of the coefficients of `c` at the faces with image
`t` and as many vertices as `t`. -/
theorem pushTwo_apply (f : α → β) (c : Finset α →₀ ZMod 2) (t : Finset β) :
    pushTwo f c t = ∑ s ∈ c.support.filter (fun s => s.image f = t ∧ #s = #t), c s := by
  rw [pushTwo, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hf : Set.InjOn f ↑s
  · rw [pushFace_of_injOn hf, Finsupp.single_apply]
    by_cases hst : s.image f = t
    · subst hst
      simp [Finset.card_image_of_injOn hf]
    · simp [hst]
  · rw [pushFace_of_not_injOn hf]
    have : ¬ (s.image f = t ∧ #s = #t) := fun ⟨hst, hc⟩ =>
      hf (Finset.injOn_of_card_image_eq (hst ▸ hc).symm)
    simp [this]

/-- Mod 2 the oriented simplex of a list without repetitions is its face. -/
theorem oriented_zmodTwo_of_nodup {l : List α} (hl : l.Nodup) :
    oriented (ZMod 2) l = single l.toFinset 1 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.nodup_cons.1 hl
    rw [oriented_cons, ih hl, cone_single, one_smul,
      coneFace_of_notMem _ (by simpa using hv), sgn_zmodTwo, one_smul, List.toFinset_cons]

/-- **`f#` is the chain map `chainMap (ZMod 2) f`** of `Simplicial/OrientedChains.lean`. -/
theorem pushTwo_eq_chainMap (f : α → β) : pushTwo f = chainMap (ZMod 2) f := by
  classical
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushTwo_single, chainMap_single,
    one_smul]
  by_cases hf : Set.InjOn f ↑s
  · have hnd : ((s.sort (· ≤ ·)).map f).Nodup :=
      (Finset.sort_nodup _ _).map_on fun a ha b hb hab =>
        hf (by simpa using ha) (by simpa using hb) hab
    have himg : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by
      ext w
      simp
    rw [pushFace_of_injOn hf, oriented_zmodTwo_of_nodup hnd, himg]
  · rw [pushFace_of_not_injOn hf, oriented_of_not_nodup]
    intro hnd
    exact hf fun a ha b hb hab => (List.inj_on_of_nodup_map hnd) (by simpa using ha)
      (by simpa using hb) hab

end TopComb.SetChain

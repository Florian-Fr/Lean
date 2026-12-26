module

public import TopComb.LexShelling.Intervals
public import TopComb.LexShelling.Semimodular

/-!
# CL-shellable posets: intervals and products

* `IsCLShellable Q`: the finite poset `Q` with least element has a CL-labeling with integers as
  labels. Other posets of labels give the same notion (`IsCLLabeling.isCLShellable`), and it is
  equivalent to the existence of a recursive atom ordering (`isCLShellable_iff`).
* `IsCLShellable.Icc`: **closed intervals** of a CL-shellable poset are CL-shellable.
* `IsRecursiveAtomOrder.prod`: a recursive atom ordering of a product: first the steps in the first
  factor, then the steps in the second one. The posets need not be finite.
* `isCLShellable_prod_iff`: **the product** of two finite posets with least elements is CL-shellable
  if and only if both factors are.
* `IsTotallySemimodular.isCLShellable`, `isCLShellable_and_dual_of_isModularLattice`: totally
  semimodular posets, and finite modular lattices together with their duals.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. II*, Trans. Amer. Math. Soc. 349
  (1997), 3945–3975.
-/

@[expose] public section

open CategoryTheory TauCeti.AbstractSimplicialComplex

universe w u v

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

-- The order of `P × Q` gives the category on `P × Q`, not the product of the categories.
attribute [-instance] CategoryTheory.prod' CategoryTheory.prod

/-! ### CL-shellable posets -/

/-- A poset with least element is **CL-shellable** if it has a CL-labeling. Integers are sufficient
as labels. -/
def IsCLShellable (Q : Type u) [PartialOrder Q] [OrderBot Q] : Prop :=
  ∃ κ : RootedLabeling (⊥ : Q) ℤ, IsCLLabeling κ

section Basic

variable {Q : Type u} [PartialOrder Q] [Finite Q]

/-- A poset with a CL-labeling, with labels in any preorder, is CL-shellable. -/
theorem IsCLLabeling.isCLShellable [OrderBot Q] {Λ : Type w} [Preorder Λ]
    {κ : RootedLabeling (⊥ : Q) Λ} (h : IsCLLabeling κ) : IsCLShellable Q := h.exists_int

/-- **A finite poset is CL-shellable if and only if it has a recursive atom ordering** (Björner and
Wachs). -/
theorem isCLShellable_iff [OrderBot Q] :
    IsCLShellable Q ↔ ∃ l, IsRecursiveAtomOrder (⊥ : Q) l := exists_isRecursiveAtomOrder_iff.symm

/-- **Closed intervals of CL-shellable posets are CL-shellable.** -/
theorem IsCLShellable.Icc [OrderBot Q] (h : IsCLShellable Q) (x z : Q) [Fact (x ≤ z)] :
    IsCLShellable (Set.Icc x z) := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨r, hr, -⟩ := exists_isSaturated (homOfLE (bot_le : ⊥ ≤ x))
  exact ⟨_, hκ.interval hr⟩

/-- **Upper intervals of CL-shellable posets are CL-shellable.** -/
theorem IsCLShellable.Ici [OrderBot Q] (h : IsCLShellable Q) (x : Q) :
    IsCLShellable (Set.Ici x) := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨r, hr, -⟩ := exists_isSaturated (homOfLE (bot_le : ⊥ ≤ x))
  exact ⟨_, hκ.pullback (φ := OrderEmbedding.subtype (· ∈ Set.Ici x)) (s' := ⊥) (r₀ := r)
    (ordConnected_range_subtype _) hr⟩

/-- An order embedding with order connected image that maps `⊥` to `⊥` carries CL-shellability
back. -/
theorem IsCLShellable.of_orderEmbedding [OrderBot Q] (h : IsCLShellable Q) {P : Type v}
    [PartialOrder P] [OrderBot P] (φ : P ↪o Q) (hφ : (Set.range φ).OrdConnected) :
    IsCLShellable P := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨r, hr, -⟩ := exists_isSaturated (homOfLE (bot_le : ⊥ ≤ φ ⊥))
  exact ⟨_, hκ.pullback (φ := φ) (s' := ⊥) (r₀ := r) hφ hr⟩

/-- **CL-shellable posets are shellable** (Björner and Wachs): the order complex of the poset of the
elements different from `⊥` and `⊤` is shellable, not necessarily pure. -/
theorem IsCLShellable.isNonpureShellable_Ioo [BoundedOrder Q] (h : IsCLShellable Q)
    [Nonempty (Set.Ioo (⊥ : Q) ⊤)] :
    IsNonpureShellable (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex :=
  let ⟨_, hκ⟩ := h
  hκ.isNonpureShellable_Ioo (r := .nil ⊥) trivial

/-- Finite totally semimodular posets are CL-shellable (Björner and Wachs). -/
theorem IsTotallySemimodular.isCLShellable [OrderBot Q] (h : IsTotallySemimodular Q) :
    IsCLShellable Q := by
  obtain ⟨l₁, l₂, hl, -⟩ := exists_isAtomList (⊥ : Q) fun _ => True
  exact isCLShellable_iff.mpr ⟨_, h.isRecursiveAtomOrder hl⟩

/-- **A finite modular lattice and its dual are CL-shellable.** In general the dual of a
semimodular lattice is not semimodular. -/
theorem isCLShellable_and_dual_of_isModularLattice (L : Type u) [Lattice L] [IsModularLattice L]
    [BoundedOrder L] [Finite L] : IsCLShellable L ∧ IsCLShellable Lᵒᵈ :=
  ⟨(isTotallySemimodular_of_isUpperModularLattice L).isCLShellable,
    (isTotallySemimodular_of_isUpperModularLattice Lᵒᵈ).isCLShellable⟩

end Basic

/-! ### Products -/

section Prod

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Two different elements that cover the same element lie strictly below every upper bound. -/
theorem lt_of_covBy_of_covBy {s a b t : P} (ha : s ⋖ a) (hb : s ⋖ b) (hab : a ≠ b) (hat : a ≤ t)
    (hbt : b ≤ t) : a < t := lt_of_le_of_ne hat (by
  rintro rfl
  exact ha.2 hb.lt (lt_of_le_of_ne hbt hab.symm))

theorem mem_prodAtoms_iff {x : P} {y : Q} {l₁ : List P} {l₂ : List Q}
    (h₁ : ∀ a, a ∈ l₁ ↔ x ⋖ a) (h₂ : ∀ b, b ∈ l₂ ↔ y ⋖ b) (c : P × Q) :
    c ∈ l₁.map (·, y) ++ l₂.map (x, ·) ↔ (x, y) ⋖ c := by
  obtain ⟨a, b⟩ := c
  rw [List.mem_append, List.mem_map, List.mem_map, Prod.mk_covBy_mk_iff]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨a', h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨(h₁ _).mp h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨a, (h₁ a).mpr h, rfl⟩
  · constructor
    · rintro ⟨b', h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨(h₂ _).mp h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨b, (h₂ b).mpr h, rfl⟩

/-- **Products of recursive atom orderings.** If `l₁` and `l₂` are recursive atom orderings above
`x` and `y`, then the steps from `(x, y)` in the first factor, in the order of `l₁`, followed by the
steps in the second factor, in the order of `l₂`, form a recursive atom ordering above `(x, y)`. -/
theorem IsRecursiveAtomOrder.prod {x : P} {y : Q} {l₁ : List P} {l₂ : List Q}
    (h₁ : IsRecursiveAtomOrder x l₁) (h₂ : IsRecursiveAtomOrder y l₂) :
    IsRecursiveAtomOrder (x, y) (l₁.map (·, y) ++ l₂.map (x, ·)) := by
  induction h₁ generalizing y l₂ with
  | @intro x l₁ next₁ nodup₁ mem₁ step₁ initial₁ link₁ ih₁ =>
  induction h₂ with
  | @intro y l₂ next₂ nodup₂ mem₂ step₂ initial₂ link₂ ih₂ =>
    classical
    have hh₂ : IsRecursiveAtomOrder y l₂ := .intro next₂ nodup₂ mem₂ step₂ initial₂ link₂
    -- the two cases for an element of the list and its predecessors
    have hsplit : ∀ u c v, l₁.map (·, y) ++ l₂.map (x, ·) = u ++ c :: v →
        (∃ u₁ a v₁, l₁ = u₁ ++ a :: v₁ ∧ c = (a, y) ∧ u = u₁.map (·, y)) ∨
        ∃ u₂ b v₂, l₂ = u₂ ++ b :: v₂ ∧ c = (x, b) ∧ u = l₁.map (·, y) ++ u₂.map (x, ·) := by
      intro u c v e
      rcases List.append_eq_append_iff.mp e with ⟨w, rfl, hw⟩ | ⟨w, hw, hw'⟩
      · obtain ⟨u₂, v₂, rfl, rfl, hv⟩ := List.map_eq_append_iff.mp hw
        obtain ⟨b, v₂, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hv
        exact Or.inr ⟨u₂, b, v₂, rfl, rfl, rfl⟩
      · cases w with
        | nil =>
          rw [List.nil_append] at hw'
          rw [List.append_nil] at hw
          obtain ⟨b, v₂, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hw'.symm
          exact Or.inr ⟨[], b, v₂, rfl, rfl, by simp [hw]⟩
        | cons c' w =>
          obtain ⟨rfl, -⟩ := List.cons.inj hw'
          obtain ⟨u₁, v₁, rfl, rfl, hv⟩ := List.map_eq_append_iff.mp hw
          obtain ⟨a, v₁, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hv
          exact Or.inl ⟨u₁, a, v₁, rfl, rfl, rfl⟩
    refine .intro (fun c => if c.2 = y then (next₁ c.1).map (·, y) ++ l₂.map (c.1, ·) else
      l₁.map (·, c.2) ++ (next₂ c.2).map (x, ·)) ?_ (mem_prodAtoms_iff mem₁ mem₂) ?_ ?_ ?_
    · refine List.nodup_append.mpr ⟨nodup₁.map fun _ _ h => (Prod.mk.inj h).1,
        nodup₂.map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
      rintro _ ha _ hb rfl
      replace ha := List.mem_map.mp ha
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
      exact ((mem₁ a).mp ha).ne (Prod.mk.inj e).1
    · rintro ⟨a, b⟩ hab
      rcases Prod.mk_covBy_mk_iff.mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · rw [ite_eq_left rfl]
        exact ih₁ a ha hh₂
      · rw [ite_eq_right hb.ne']
        exact ih₂ b hb
    · intro u c v e
      rcases hsplit u c v e with ⟨u₁, a, v₁, hl, rfl, rfl⟩ | ⟨u₂, b, v₂, hl, rfl, rfl⟩
      · obtain ⟨m₁, m₂, hm, hm₁, hm₂⟩ := initial₁ u₁ a v₁ hl
        refine ⟨m₁.map (·, y), m₂.map (·, y) ++ l₂.map (a, ·), ?_, ?_, ?_⟩
        · rw [ite_eq_left rfl, hm, List.map_append, List.append_assoc]
        · intro z hz
          replace hz := List.mem_map.mp hz
          obtain ⟨z, hz, rfl⟩ := hz
          obtain ⟨b, hb, hbz⟩ := hm₁ z hz
          exact ⟨(b, y), List.mem_map_of_mem hb, Prod.mk_lt_mk_iff_left.mpr hbz⟩
        · intro z hz c hc hcz
          replace hc := List.mem_map.mp hc
          obtain ⟨c, hc, rfl⟩ := hc
          replace hz := List.mem_append.mp hz
          rcases hz with hz | hz
          · replace hz := List.mem_map.mp hz
            obtain ⟨z, hz, rfl⟩ := hz
            exact hm₂ z hz c hc (Prod.mk_lt_mk_iff_left.mp hcz)
          · replace hz := List.mem_map.mp hz
            obtain ⟨z, hz, rfl⟩ := hz
            have hca : c ≤ a := hcz.le.1
            have hc' : x ⋖ c := (mem₁ c).mp (hl ▸ List.mem_append_left _ hc)
            have ha' : x ⋖ a := (mem₁ a).mp (hl ▸ by simp)
            obtain rfl := (ha'.eq_or_eq hc'.le hca).resolve_left hc'.ne'
            rw [hl] at nodup₁
            exact (List.nodup_append.mp nodup₁).2.2 c hc c List.mem_cons_self rfl
      · obtain ⟨m₁, m₂, hm, hm₁, hm₂⟩ := initial₂ u₂ b v₂ hl
        have hb : y ⋖ b := (mem₂ b).mp (hl ▸ by simp)
        refine ⟨l₁.map (·, b) ++ m₁.map (x, ·), m₂.map (x, ·), ?_, ?_, ?_⟩
        · rw [ite_eq_right hb.ne', hm, List.map_append, List.append_assoc]
        · intro z hz
          replace hz := List.mem_append.mp hz
          rcases hz with hz | hz
          · replace hz := List.mem_map.mp hz
            obtain ⟨z, hz, rfl⟩ := hz
            exact ⟨(z, y), List.mem_append_left _ (List.mem_map_of_mem hz),
              Prod.mk_lt_mk_iff_right.mpr hb.lt⟩
          · replace hz := List.mem_map.mp hz
            obtain ⟨z, hz, rfl⟩ := hz
            obtain ⟨c, hc, hcz⟩ := hm₁ z hz
            exact ⟨(x, c), List.mem_append_right _ (List.mem_map_of_mem hc),
              Prod.mk_lt_mk_iff_right.mpr hcz⟩
        · intro z hz c hc hcz
          replace hz := List.mem_map.mp hz
          obtain ⟨z, hz, rfl⟩ := hz
          replace hc := List.mem_append.mp hc
          rcases hc with hc | hc
          · replace hc := List.mem_map.mp hc
            obtain ⟨c, hc, rfl⟩ := hc
            exact ((mem₁ c).mp hc).lt.not_ge hcz.le.1
          · replace hc := List.mem_map.mp hc
            obtain ⟨c, hc, rfl⟩ := hc
            exact hm₂ z hz c hc (Prod.mk_lt_mk_iff_right.mp hcz)
    · rintro u c v e d hd ⟨t₁, t₂⟩ hct hdt
      rcases hsplit u c v e with ⟨u₁, a, v₁, hl, rfl, rfl⟩ | ⟨u₂, b, v₂, hl, rfl, rfl⟩
      · replace hd := List.mem_map.mp hd
        obtain ⟨d, hd, rfl⟩ := hd
        have hd' : x ⋖ d := (mem₁ d).mp (hl ▸ List.mem_append_left _ hd)
        have ha' : x ⋖ a := (mem₁ a).mp (hl ▸ by simp)
        have hne : a ≠ d := by
          rintro rfl
          rw [hl] at nodup₁
          exact (List.nodup_append.mp nodup₁).2.2 a hd a List.mem_cons_self rfl
        obtain ⟨z, hz, hzt, c, hc, hcz⟩ := link₁ u₁ a v₁ hl d hd t₁
          (lt_of_covBy_of_covBy ha' hd' hne hct.le.1 hdt.le.1)
          (lt_of_covBy_of_covBy hd' ha' hne.symm hdt.le.1 hct.le.1)
        exact ⟨(z, y), Prod.mk_covBy_mk_iff_left.mpr hz, ⟨hzt, hct.le.2⟩, (c, y),
          List.mem_map_of_mem hc, Prod.mk_lt_mk_iff_left.mpr hcz⟩
      · have hb' : y ⋖ b := (mem₂ b).mp (hl ▸ by simp)
        replace hd := List.mem_append.mp hd
        rcases hd with hd | hd
        · replace hd := List.mem_map.mp hd
          obtain ⟨d, hd, rfl⟩ := hd
          exact ⟨(d, b), Prod.mk_covBy_mk_iff_left.mpr ((mem₁ d).mp hd), ⟨hdt.le.1, hct.le.2⟩,
            (d, y), List.mem_append_left _ (List.mem_map_of_mem hd),
            Prod.mk_lt_mk_iff_right.mpr hb'.lt⟩
        · replace hd := List.mem_map.mp hd
          obtain ⟨d, hd, rfl⟩ := hd
          have hd' : y ⋖ d := (mem₂ d).mp (hl ▸ List.mem_append_left _ hd)
          have hne : b ≠ d := by
            rintro rfl
            rw [hl] at nodup₂
            exact (List.nodup_append.mp nodup₂).2.2 b hd b List.mem_cons_self rfl
          obtain ⟨z, hz, hzt, c, hc, hcz⟩ := link₂ u₂ b v₂ hl d hd t₂
            (lt_of_covBy_of_covBy hb' hd' hne hct.le.2 hdt.le.2)
            (lt_of_covBy_of_covBy hd' hb' hne.symm hdt.le.2 hct.le.2)
          exact ⟨(x, z), Prod.mk_covBy_mk_iff_right.mpr hz, ⟨hct.le.1, hzt⟩, (x, c),
            List.mem_append_right _ (List.mem_map_of_mem hc), Prod.mk_lt_mk_iff_right.mpr hcz⟩

/-- **Products of CL-shellable posets** (Björner and Wachs). The product of two finite posets with
least elements is CL-shellable if and only if both posets are CL-shellable. -/
theorem isCLShellable_prod_iff [Finite P] [Finite Q] [OrderBot P] [OrderBot Q] :
    IsCLShellable (P × Q) ↔ IsCLShellable P ∧ IsCLShellable Q := by
  constructor
  · intro h
    refine ⟨h.of_orderEmbedding (OrderEmbedding.ofMapLEIff (fun p : P => (p, (⊥ : Q)))
        fun a b => Prod.mk_le_mk_iff_left) ⟨?_⟩,
      h.of_orderEmbedding (OrderEmbedding.ofMapLEIff (fun q : Q => ((⊥ : P), q))
        fun a b => Prod.mk_le_mk_iff_right) ⟨?_⟩⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨c₁, c₂⟩ hc
      exact ⟨c₁, Prod.ext rfl (le_bot_iff.mp hc.2.2).symm⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨c₁, c₂⟩ hc
      exact ⟨c₂, Prod.ext (le_bot_iff.mp hc.2.1).symm rfl⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨l₁, h₁⟩ := isCLShellable_iff.mp h₁
    obtain ⟨l₂, h₂⟩ := isCLShellable_iff.mp h₂
    exact isCLShellable_iff.mpr ⟨_, h₁.prod h₂⟩

end Prod

end TopComb.LexShelling

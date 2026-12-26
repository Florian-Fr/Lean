module

public import TopComb.CohenMacaulay.Join
public import TopComb.GraphComplexes.MatchingZModThree
public import TopComb.PosetFibers.FiberTheorem
public import TopComb.PosetFibers.HomologySwap
public import TopComb.Simplicial.Homology.RedHomVanishing

/-!
# The poset fiber theorem in homology

Let `f : P → Q` be a monotone map of finite posets and `R` a commutative ring. Suppose that for
every `q` the reduced homology of `Δ(f⁻¹(Q_{≤ q}))` with coefficients in `R` vanishes in the
degrees up to the dimension of `Δ(f⁻¹(Q_{< q}))`. Then

`H̃_d(Δ(P)) ≅ H̃_d(Δ(Q)) × ∏_q H̃_d(Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q}))` for all `d`.

* `TopComb.simplicialRedHom R K d`: the reduced simplicial homology of the complex `K`.
* `TopComb.nonempty_simplicialRedHom_orderComplex_equiv`: the theorem.
* `TopComb.isAcyclicBelow_orderComplex_iff_fiberJoin`: the vanishing of the homology below a given
  degree.

## References

* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open Finsupp (single linearCombination)

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Homology for a given order of the vertices -/

section SimplicialRedHom

variable {ι κ : Type*} {R : Type*} [CommRing R]

/-- The reduced simplicial homology `H̃_d(K; R)`. The signs of the boundary map are given by a
chosen linear order of the vertices, which is not related to a partial order on them. By
`TopComb.nonempty_simplicialRedHom_equiv` the homology for any linear order is isomorphic. -/
abbrev simplicialRedHom (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    Type _ :=
  @SetChain.RedHom ι (Classical.choice (exists_linearOrder ι)) R _ (augFaces K) d

theorem augFaces_map [DecidableEq κ] (K : PreAbstractSimplicialComplex ι) (f : ι → κ)
    (t : Finset κ) : t ∈ augFaces (K.map f) ↔ ∃ s ∈ augFaces K, s.image f = t := by
  rw [mem_augFaces, mem_map_iff]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, empty_mem_augFaces, Finset.image_empty _⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (Finset.image_empty _)
    · exact .inr ⟨s, hs, rfl⟩

/-- An injective map of the vertices induces an isomorphism of the reduced homology of a complex and
of its image. -/
theorem nonempty_simplicialRedHom_map_equiv [i : DecidableEq κ] (K : PreAbstractSimplicialComplex ι)
    {f : ι → κ} (hf : Function.Injective f) (d : ℕ) :
    Nonempty (simplicialRedHom R K d ≃ₗ[R] simplicialRedHom R (K.map f) d) := by
  let oι := Classical.choice (exists_linearOrder ι)
  let oκ := Classical.choice (exists_linearOrder κ)
  obtain rfl : i = oκ.toDecidableEq := Subsingleton.elim _ _
  exact GraphComplexes.nonempty_redHom_equiv_of_image R hf (augFaces_map K f) d

/-- The reduced homology does not depend on the linear order of the vertices. -/
theorem nonempty_simplicialRedHom_equiv [o : LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) : Nonempty (simplicialRedHom R K d ≃ₗ[R] SetChain.RedHom R (augFaces K) d) :=
  @GraphComplexes.nonempty_redHom_equiv_of_image ι ι (Classical.choice (exists_linearOrder ι)) o R _
    id Function.injective_id _ _ (fun t => by simp) d

/-- For a complex with a vertex, the condition `TopComb.IsAcyclicBelow` in terms of the reduced
homology groups in nonnegative degrees. -/
theorem isAcyclicBelow_iff_subsingleton {K : PreAbstractSimplicialComplex ι} {s : Finset ι}
    (hs : s ∈ K) (m : ℕ) :
    IsAcyclicBelow R K m ↔ ∀ d, d + 1 < m → Subsingleton (simplicialRedHom R K d) := by
  let := Classical.choice (exists_linearOrder ι)
  rw [isAcyclicBelow_iff]
  refine ⟨fun h d hd => subsingleton_redHom_iff.2 (h _ hd), fun h j hj => ?_⟩
  rcases j with _ | d
  · exact isAcyclicBelow_one_of_mem hs _ 0 one_pos
  · exact subsingleton_redHom_iff.1 (h d hj)

end SimplicialRedHom

section Fiber

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {R : Type*} [CommRing R]

theorem mem_augFaces_fullSub_orderComplex {X : Type*} [Preorder X] {S : Set X} {s : Finset X} :
    s ∈ augFaces Δ[S] ↔ (∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) ∧ ∀ a ∈ s, a ∈ S := by
  rw [mem_augFaces, mem_fullSub_orderComplex]
  constructor
  · rintro (rfl | h)
    · simp
    · exact h.2
  · exact fun h => s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩

theorem augFaces_sup {ι : Type*} (K L : PreAbstractSimplicialComplex ι) :
    augFaces (K ⊔ L) = augFaces K ∪ augFaces L := by
  ext s
  change s = ∅ ∨ (s ∈ K ∨ s ∈ L) ↔ (s = ∅ ∨ s ∈ K) ∨ (s = ∅ ∨ s ∈ L)
  tauto

open Nerve.MappingCylinder

/-- One step of the proof of the fiber theorem in homology: the elements of the fiber of `q` are
replaced by `q`. -/
private theorem nonempty_simplicialRedHom_stage [Finite Q] (f : P →o Q) {q : Q} {n : ℕ}
    (hdim : ∀ σ ∈ Δ[{p | f p < q}], σ.card ≤ n)
    (hacy : IsAcyclicBelow R Δ[{p | f p ≤ q}] (n + 1))
    {U : Set Q} (hqU : q ∉ U) (hU : ∀ u, q < u → u ∈ U) (hU' : ∀ u ∈ U, ¬ u ≤ q) (d : ℕ) :
    Nonempty (simplicialRedHom R Δ[cylinderStage f U] d ≃ₗ[R]
      simplicialRedHom R Δ[cylinderStage f (insert q U)] d ×
        simplicialRedHom R Δ[inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q] d) := by
  classical
  obtain ⟨hYK, hYC, hUK, hUC⟩ := cylinderStage_step f hqU hU hU'
  set SK := inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q with hSK
  set SY : Set (Nerve.MappingCylinder f) := inl f '' {p | f p ∉ insert q U} ∪ inr f '' U with hSY
  set SL := inl f '' {p | f p < q} ∪ inr f '' Set.Ioi q with hSL
  have hacy' : IsAcyclicBelow R Δ[inl f '' {p | f p ≤ q}] (n + 1) := by
    rw [← map_fullSub_orderComplex_image]
    exact (isAcyclicBelow_map_iff (inl f).injective).2 hacy
  set r : Finset (Nerve.MappingCylinder f) := (Set.toFinite (inr f '' Set.Ioi q)).toFinset with hr
  have hrmem : ∀ x, x ∈ r ↔ ∃ u, q < u ∧ inr f u = x := fun x => by
    rw [hr, Set.Finite.mem_toFinset]
    rfl
  have hq : ∀ a ∈ SL, a ≤ inr f q ∨ inr f q ≤ a := by
    rintro a (⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl (inl_le_inr.2 (le_of_lt hp))
    · exact Or.inr ((inr f).monotone (le_of_lt hu))
  have key := @SetChain.nonempty_redHom_equiv_swap_join _
    (Classical.choice (exists_linearOrder (Nerve.MappingCylinder f))) R _
    (augFaces Δ[SY]) (augFaces Δ[SK]) (augFaces Δ[insert (inr f q) SL]) (augFaces Δ[SL])
    (augFaces Δ[inl f '' {p | f p < q}]) (augFaces Δ[inl f '' {p | f p ≤ q}]) (inr f q) r n d
    augFaces_down augFaces_down (by
      rw [← hYK]
      ext s
      simp only [Set.mem_inter_iff, mem_augFaces_fullSub_orderComplex]
      exact ⟨fun h => ⟨h.1.1, fun a ha => ⟨h.1.2 a ha, h.2.2 a ha⟩⟩,
        fun h => ⟨⟨h.1, fun a ha => (h.2 a ha).1⟩, h.1, fun a ha => (h.2 a ha).2⟩⟩)
    (by
      intro s t hst
      simp only [mem_augFaces_fullSub_orderComplex]
      constructor
      · exact fun h => ⟨fun a ha b hb => h.1 a ((hst a).1 ha).1 b ((hst b).1 hb).1,
          fun a ha => (h.2 a ((hst a).1 ha).1).resolve_left ((hst a).1 ha).2⟩
      · rintro ⟨hch, hS⟩
        refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
        · by_cases hae : a = inr f q
          · subst hae
            by_cases hbe : b = inr f q
            · exact Or.inl hbe.ge
            · exact (hq b (hS b ((hst b).2 ⟨hb, hbe⟩))).symm
          · by_cases hbe : b = inr f q
            · subst hbe
              exact hq a (hS a ((hst a).2 ⟨ha, hae⟩))
            · exact hch a ((hst a).2 ⟨ha, hae⟩) b ((hst b).2 ⟨hb, hbe⟩)
        · by_cases hae : a = inr f q
          exacts [Or.inl hae, Or.inr (hS a ((hst a).2 ⟨ha, hae⟩))])
    (by
      intro s hs hqs
      rcases (mem_augFaces_fullSub_orderComplex.1 hs).2 _ hqs with ⟨p, -, hp⟩ | ⟨u, hu, h⟩
      · exact inl_ne_inr hp
      · exact hqU ((inr f).injective h ▸ hu))
    augFaces_down
    (augFaces_mono (fullSub_mono _ (Set.image_mono fun p hp => le_of_lt hp)))
    (by
      intro s hs x hx hxr
      obtain ⟨p, -, rfl⟩ := (mem_augFaces_fullSub_orderComplex.1 hs).2 x hx
      obtain ⟨u, -, hu⟩ := (hrmem _).1 hxr
      exact inl_ne_inr hu.symm)
    (by
      intro s hs
      rw [← map_fullSub_orderComplex_image, augFaces_map] at hs
      obtain ⟨t, rfl | ht, rfl⟩ := hs
      · simp
      · exact Finset.card_image_le.trans (hdim t ht))
    (hacy' _)
    (by
      intro s hs t hst
      obtain ⟨hch, hS⟩ := mem_augFaces_fullSub_orderComplex.1 hs
      refine mem_augFaces_fullSub_orderComplex.2 ⟨fun a ha b hb => hch a ((hst a).1 ha).1
        b ((hst b).1 hb).1, fun a ha => ?_⟩
      obtain ⟨has, har⟩ := (hst a).1 ha
      exact (hS a has).resolve_right fun ⟨u, hu, hua⟩ => har ((hrmem a).2 ⟨u, hu, hua⟩))
    (by
      intro s hs t ht u hu
      obtain ⟨hch, hS⟩ := mem_augFaces_fullSub_orderComplex.1 hs
      obtain ⟨hch', hS'⟩ := mem_augFaces_fullSub_orderComplex.1 ht
      have hle : ∀ a ∈ t, ∀ b, b ∈ r → a ≤ b := by
        intro a ha b hb
        obtain ⟨p, hp, rfl⟩ := hS' a ha
        obtain ⟨x, hx, rfl⟩ := (hrmem b).1 hb
        exact inl_le_inr.2 (hp.trans hx.le)
      refine mem_augFaces_fullSub_orderComplex.2 ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
      · rcases (hu a).1 ha with ha | ⟨ha, har⟩ <;> rcases (hu b).1 hb with hb | ⟨hb, hbr⟩
        · exact hch' a ha b hb
        · exact Or.inl (hle a ha b hbr)
        · exact Or.inr (hle b hb a har)
        · exact hch a ha b hb
      · rcases (hu a).1 ha with ha | ⟨ha, har⟩
        · exact Or.inl (hS' a ha)
        · exact Or.inr ((hrmem a).1 har))
  rwa [← augFaces_sup, ← augFaces_sup, hUK, hUC] at key

/-- A product over a finite set with one further element. -/
private theorem nonempty_pi_insert_equiv {ι J : Type*} (K : J → PreAbstractSimplicialComplex ι)
    (d : ℕ) [DecidableEq J] {U : Finset J} {q : J} (hq : q ∉ U) :
    Nonempty ((simplicialRedHom R (K q) d × ∀ u : U, simplicialRedHom R (K u) d) ≃ₗ[R]
      ∀ u : ↥(insert q U), simplicialRedHom R (K u) d) := by
  let φ : (∀ u : ↥(insert q U), simplicialRedHom R (K u) d) →ₗ[R]
      simplicialRedHom R (K q) d × ∀ u : U, simplicialRedHom R (K u) d :=
    (LinearMap.proj (⟨q, Finset.mem_insert_self q U⟩ : ↥(insert q U))).prod
      (LinearMap.pi fun u => LinearMap.proj (⟨u.1, Finset.mem_insert_of_mem u.2⟩ : ↥(insert q U)))
  suffices h : Function.Bijective φ from ⟨(LinearEquiv.ofBijective φ h).symm⟩
  refine ⟨fun x y hxy => ?_, fun ⟨a, g⟩ => ?_⟩
  · funext ⟨u, hu⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · exact h₁
    · exact congrFun h₂ ⟨u, hu'⟩
  · refine ⟨fun u => if h : u.1 = q then
      (LinearEquiv.cast (R := R) (M := fun q => simplicialRedHom R (K q) d) h.symm) a else
      g ⟨u.1, (Finset.mem_insert.1 u.2).resolve_left h⟩, Prod.ext ?_ (funext fun u => ?_)⟩
    · exact dite_eq_left rfl
    · exact dite_eq_right fun h : u.1 = q => hq (h ▸ u.2)

variable [Finite Q]

/-- **The poset fiber theorem in homology** (A. Björner, M. L. Wachs, V. Welker, *Poset fiber
theorems*). Let `f : P → Q` be a monotone map of finite posets and `R` a commutative ring. Suppose
that for every `q` there is a number `n q` such that the chains in `f⁻¹(Q_{< q})` have at most `n q`
elements, and that the reduced homology of `Δ(f⁻¹(Q_{≤ q}))` vanishes in the degrees at most
`n q - 1`. Then the reduced homology of `Δ(P)` is the direct sum of that of `Δ(Q)` and of the
joins `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`. -/
theorem nonempty_simplicialRedHom_orderComplex_equiv (f : P →o Q) (n : Q → ℕ)
    (hdim : ∀ q, ∀ σ ∈ Δ[{p | f p < q}], σ.card ≤ n q)
    (hacy : ∀ q, IsAcyclicBelow R Δ[{p | f p ≤ q}] (n q + 1)) (d : ℕ) :
    Nonempty (simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex d ≃ₗ[R]
      simplicialRedHom R (orderComplex Q).toPreAbstractSimplicialComplex d ×
        ∀ q, simplicialRedHom R (fiberJoin f q) d) := by
  classical
  have := Fintype.ofFinite Q
  let K : Q → PreAbstractSimplicialComplex (Nerve.MappingCylinder f) := fun q =>
    Δ[inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q]
  have hrange {X : Type u} [PartialOrder X] (e : X ↪o Nerve.MappingCylinder f) :
      Nonempty (simplicialRedHom R
        (orderComplex X).toPreAbstractSimplicialComplex d ≃ₗ[R]
          simplicialRedHom R Δ[Set.range e] d) := by
    have h := nonempty_simplicialRedHom_map_equiv (R := R) Δ[(Set.univ : Set X)] e.injective d
    rwa [map_fullSub_orderComplex_image, Set.image_univ, fullSub_univ] at h
  have stage : ∀ U : Finset Q, (∀ u ∈ U, ∀ v, u ≤ v → v ∈ U) →
      Nonempty (simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex d ≃ₗ[R]
        simplicialRedHom R Δ[cylinderStage f ↑U] d × ∀ u : U, simplicialRedHom R (K u) d) := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have h₁ : cylinderStage f (↑(∅ : Finset Q)) = Set.range (inl f) := by
        simp [cylinderStage]
      obtain ⟨e⟩ := hrange (inl f)
      rw [h₁]
      have : IsEmpty (↥(∅ : Finset Q)) := ⟨fun u => Finset.notMem_empty _ u.2⟩
      exact ⟨e.trans (LinearEquiv.prodUnique (R := R)).symm⟩
    obtain ⟨q, hq⟩ := Finset.exists_minimal hne
    have hqU : q ∈ U := hq.prop
    have hup : ∀ u ∈ U.erase q, ∀ v, u ≤ v → v ∈ U.erase q := by
      intro u hu v huv
      obtain ⟨huq, huU⟩ := Finset.mem_erase.1 hu
      refine Finset.mem_erase.2 ⟨?_, hU u huU v huv⟩
      rintro rfl
      exact huq (le_antisymm huv (hq.le_of_le huU huv))
    obtain ⟨e⟩ := ih _ (Finset.erase_ssubset hqU) hup
    obtain ⟨e'⟩ := nonempty_simplicialRedHom_stage (R := R) f (hdim q) (hacy q) (U := ↑(U.erase q))
      (by simp) (fun u hu => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hu.ne', hU q hqU u hu.le⟩))
      (fun u hu hle => by
        obtain ⟨huq, huU⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
        exact huq (le_antisymm hle (hq.le_of_le huU hle))) d
    obtain ⟨e''⟩ := nonempty_pi_insert_equiv (R := R) K d
      (Finset.notMem_erase q U)
    have hins := Finset.insert_erase hqU
    rw [← Finset.coe_insert, hins] at e'
    have e₃ := e.trans ((e'.prodCongr (LinearEquiv.refl R _)).trans
      ((LinearEquiv.prodAssoc R _ _ _).trans ((LinearEquiv.refl R _).prodCongr e'')))
    rw [hins] at e₃
    exact ⟨e₃⟩
  obtain ⟨e⟩ := stage Finset.univ fun _ _ v _ => Finset.mem_univ v
  have h₁ : cylinderStage f ↑(Finset.univ : Finset Q) = Set.range (inr f) := by
    simp [cylinderStage]
  rw [h₁] at e
  obtain ⟨e₁⟩ := hrange (inr f)
  have hinj : Function.Injective (Sum.elim (inl f) (inr f) : P ⊕ Q → Nerve.MappingCylinder f) :=
    (inl f).injective.sumElim (inr f).injective fun _ _ => inl_ne_inr
  have e₂ (q : Q) :
      Nonempty (simplicialRedHom R (fiberJoin f q) d ≃ₗ[R] simplicialRedHom R (K q) d) := by
    have h := nonempty_simplicialRedHom_map_equiv (R := R) (fiberJoin f q) hinj d
    rwa [map_fiberJoin] at h
  let e₄ : (∀ u : (Finset.univ : Finset Q), simplicialRedHom R (K u) d) ≃ₗ[R]
      ∀ q, simplicialRedHom R (K q) d :=
    LinearEquiv.piCongrLeft R (fun q => simplicialRedHom R (K q) d)
      (Equiv.subtypeUnivEquiv Finset.mem_univ)
  exact ⟨e.trans (e₁.symm.prodCongr (e₄.trans
    (LinearEquiv.piCongrRight fun q => (e₂ q).some.symm)))⟩

/-- **The vanishing of the homology in the poset fiber theorem.** Under the hypotheses of
`TopComb.nonempty_simplicialRedHom_orderComplex_equiv`, the reduced homology of `Δ(P)` vanishes in
the degrees below `m - 1` if and only if this holds for `Δ(Q)` and for all complexes
`Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`. -/
theorem isAcyclicBelow_orderComplex_iff_fiberJoin [Nontrivial R] (f : P →o Q) (n : Q → ℕ)
    (hdim : ∀ q, ∀ σ ∈ Δ[{p | f p < q}], σ.card ≤ n q)
    (hacy : ∀ q, IsAcyclicBelow R Δ[{p | f p ≤ q}] (n q + 1)) (m : ℕ) :
    IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex m ↔
      IsAcyclicBelow R (orderComplex Q).toPreAbstractSimplicialComplex m ∧
        ∀ q, IsAcyclicBelow R (fiberJoin f q) m := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · have hP : IsEmpty P := ⟨fun p => hQ.false (f p)⟩
    have key {X Y : Type u} [PartialOrder X] [PartialOrder Y] [IsEmpty X] [IsEmpty Y] :
        IsAcyclicBelow R (orderComplex X).toPreAbstractSimplicialComplex m →
          IsAcyclicBelow R (orderComplex Y).toPreAbstractSimplicialComplex m := by
      intro h
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact isAcyclicBelow_zero
      · obtain ⟨v, -⟩ := (h.mono hm).exists_mem
        exact isEmptyElim v
    exact ⟨fun h => ⟨key h, fun q => isEmptyElim q⟩, fun h => key h.1⟩
  have hfib (q : Q) : ∃ p, f p ≤ q := by
    obtain ⟨p, hp⟩ := ((hacy q).mono (Nat.le_add_left 1 _)).exists_mem
    exact ⟨p, singleton_mem_fullSub_orderComplex.1 hp⟩
  obtain ⟨p₀, -⟩ := hfib q₀
  have hJ (q : Q) : ∃ s, s ∈ fiberJoin f q := by
    obtain ⟨p, hp⟩ := hfib q
    refine ⟨{Sum.inl p}, mem_join_iff.2 ⟨Finset.singleton_nonempty _, Or.inr ?_,
      Or.inl (by ext; simp)⟩⟩
    have : ({Sum.inl p} : Finset (P ⊕ Q)).toLeft = {p} := by ext; simp
    rw [this]
    exact singleton_mem_fullSub_orderComplex.2 hp
  rw [isAcyclicBelow_iff_subsingleton ((orderComplex P).singleton_mem p₀),
    isAcyclicBelow_iff_subsingleton ((orderComplex Q).singleton_mem q₀)]
  have hsub (d : ℕ) :
      Subsingleton (simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex d)
      ↔ Subsingleton (simplicialRedHom R (orderComplex Q).toPreAbstractSimplicialComplex d) ∧
        ∀ q, Subsingleton (simplicialRedHom R (fiberJoin f q) d) := by
    obtain ⟨e⟩ := nonempty_simplicialRedHom_orderComplex_equiv f n hdim hacy d
    rw [e.toEquiv.subsingleton_congr]
    constructor
    · intro h
      refine ⟨⟨fun a b => (Prod.ext_iff.1 (h.elim (a, 0) (b, 0))).1⟩, fun q => ⟨fun a b => ?_⟩⟩
      classical
      have := congrFun (Prod.ext_iff.1 (h.elim (0, Pi.single q a) (0, Pi.single q b))).2 q
      simpa using this
    · rintro ⟨h₁, h₂⟩
      infer_instance
  constructor
  · exact fun h => ⟨fun d hd => ((hsub d).1 (h d hd)).1, fun q =>
      (isAcyclicBelow_iff_subsingleton (hJ q).choose_spec m).2
        fun d hd => ((hsub d).1 (h d hd)).2 q⟩
  · exact fun h d hd => (hsub d).2 ⟨h.1 d hd, fun q =>
      (isAcyclicBelow_iff_subsingleton (hJ q).choose_spec m).1 (h.2 q) d hd⟩

end Fiber

end TopComb

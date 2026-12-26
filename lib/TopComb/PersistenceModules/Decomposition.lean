module

public import TopComb.PersistenceModules.Uniqueness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.Artinian.Module

/-!
# Pointwise finite-dimensional persistence modules are sums of interval modules

**Theorem** (`exists_intervalDecomposition`, W. Crawley-Boevey, *Decomposition of pointwise
finite-dimensional persistence modules*, arXiv:1210.0819; for arbitrary linear orders M. B. Botnan
and W. Crawley-Boevey, *Decomposition of persistence modules*, arXiv:1811.08946). Every pointwise
finite-dimensional persistence module over a field, indexed by a linear order, is a direct sum of
interval modules.

The barcode is canonical: `BarIndex V` consists of the pairs of a nonempty interval `S` and a number
less than the multiplicity `barMultiplicity V S`, the dimension of the quotient `BarQuotient V S t`,
and `barcode V : BarIndex V → Set P` is the family of these intervals. The structure
`intervalDecomposition V` is an interval decomposition of `V` with this barcode, and two pointwise
finite-dimensional modules are isomorphic if and only if they have the same multiplicities
(`nonempty_iso_iff_barMultiplicity_eq`). Finite linear orders (representations of the
equioriented quiver of type `A`), the integers and the real line are special cases.

## The proof

For an interval `S` the structure maps between indices of `S` map `barPlus V S s` onto
`barPlus V S t`, and a vector lies in `barMinus V S s` if and only if its image lies in
`barMinus V S t`. A family of subspaces `U_t ≤ barPlus V S t`, `t ∈ S`, that is preserved by the
structure maps, spans `barPlus` modulo `barMinus` and is minimal with these properties is a family
of complements of `barMinus` with isomorphisms between them (`exists_compatible_complement`). It
exists by Zorn's lemma, because descending chains of subspaces of a finite-dimensional space
stabilize. At every index `t` the vector space `V_t` is the direct sum of these complements over
the intervals that contain `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set
open scoped Classical

universe u v w

namespace TopComb.PersistenceModules

variable {k : Type u} [Field k] {P : Type*} [LinearOrder P] {V : P ⥤ ModuleCat.{v} k}

/-- A monotone family in a partial order with descending chain condition attains its minimum. -/
private theorem exists_min_of_monotoneOn {L : Type*} [PartialOrder L] [WellFoundedLT L] {R : P → L}
    {T : Set P} (hR : MonotoneOn R T) (hT : T.Nonempty) : ∃ s ∈ T, ∀ r ∈ T, R s ≤ R r := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := wellFounded_lt.has_min (R '' T) (hT.image R)
  refine ⟨s, hs, fun r hr ↦ ?_⟩
  rcases le_total s r with h | h
  · exact hR hs hr h
  · exact ((hR hr hs h).eq_of_not_lt (hmin _ ⟨r, hr, rfl⟩)).ge

section Complement

variable {S : Set P} {M N : ∀ t, Submodule k (V.obj t)}

/-- The families of subspaces of `M` that are preserved by the structure maps between indices of `S`
and span `M` modulo `N`. -/
private def SpanningFamily (S : Set P) (M N U : ∀ t, Submodule k (V.obj t)) : Prop :=
  (∀ t ∈ S, U t ≤ M t ∧ M t ≤ U t ⊔ N t) ∧
    ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → ∀ x ∈ U s, structureMap V h x ∈ U t

private theorem exists_least_of_chain [IsPointwiseFinite V]
    {c : Set (∀ t, Submodule k (V.obj t))} (hchain : IsChain (· ≤ ·) c) (hne : c.Nonempty) (t : P) :
    ∃ U ∈ c, ∀ W ∈ c, U t ≤ W t := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun U : ∀ t, Submodule k (V.obj t) ↦ U t) '' c) (hne.image _)
  refine ⟨U, hU, fun W hW ↦ ?_⟩
  rcases hchain.total hU hW with h | h
  · exact h t
  · by_contra h'
    exact hmin (W t) ⟨W, hW, rfl⟩ (lt_of_le_not_ge (h t) h')

private theorem exists_lowerBound_spanningFamily [IsPointwiseFinite V]
    (c : Set (∀ t, Submodule k (V.obj t))) (hc : ∀ U ∈ c, SpanningFamily S M N U)
    (hchain : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∃ W, SpanningFamily S M N W ∧ ∀ U ∈ c, W ≤ U := by
  let W (t : P) : Submodule k (V.obj t) := ⨅ (U : ∀ t, Submodule k (V.obj t)) (_ : U ∈ c), U t
  have hW (U) (hU : U ∈ c) (t : P) : W t ≤ U t := iInf₂_le U hU
  refine ⟨W, ⟨fun t ht ↦ ?_, fun s t h hs ht x hx ↦ ?_⟩, fun U hU ↦ hW U hU⟩
  · obtain ⟨U, hU, hUmin⟩ := exists_least_of_chain hchain hne t
    refine ⟨(hW U hU t).trans ((hc U hU).1 t ht).1, ?_⟩
    exact ((hc U hU).1 t ht).2.trans (sup_le_sup_right (le_iInf₂ hUmin) _)
  · refine (Submodule.mem_iInf _).2 fun U ↦ (Submodule.mem_iInf _).2 fun hU ↦ ?_
    exact (hc U hU).2 s t h hs ht x (hW U hU s hx)

private theorem exists_minimal_spanningFamily [IsPointwiseFinite V]
    (hM : ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → ∀ x ∈ M s, structureMap V h x ∈ M t) :
    ∃ U, SpanningFamily S M N U ∧ ∀ U', SpanningFamily S M N U' → U' ≤ U → U ≤ U' := by
  obtain ⟨U, -, hU, hmin⟩ := zorn_le_nonempty₀ (α := (∀ t, Submodule k (V.obj t))ᵒᵈ)
    (OrderDual.ofDual ⁻¹' {U | SpanningFamily S M N U}) (fun c hc hchain y hy ↦ by
      obtain ⟨W, hW, hle⟩ := exists_lowerBound_spanningFamily (OrderDual.toDual ⁻¹' c)
        (fun U hU ↦ hc hU) hchain.symm ⟨y, hy⟩
      exact ⟨OrderDual.toDual W, hW, fun U hU ↦ hle _ hU⟩)
    (OrderDual.toDual M) ⟨fun t _ ↦ ⟨le_rfl, le_sup_left⟩, hM⟩
  exact ⟨OrderDual.ofDual U, hU, fun U' hU' hle ↦ hmin (y := OrderDual.toDual U') hU' hle⟩

/-- **Compatible complements.** Let `V` be a pointwise finite-dimensional persistence module, let
`S` be a set of indices and let `N t ≤ M t ≤ V_t` be subspaces such that the structure maps between
indices of `S` map `M` onto `M` and detect membership in `N`. Then there are complements `U t` of
`N t` in `M t`, for `t ∈ S`, that the structure maps map onto each other. -/
theorem exists_compatible_complement [IsPointwiseFinite V]
    (hM : ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → (M s).map (structureMap V h) = M t)
    (hN : ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → ∀ x ∈ M s, structureMap V h x ∈ N t ↔ x ∈ N s)
    (hNM : ∀ t ∈ S, N t ≤ M t) :
    ∃ U : ∀ t, Submodule k (V.obj t),
      (∀ t ∈ S, U t ≤ M t ∧ M t ≤ U t ⊔ N t ∧ U t ⊓ N t = ⊥) ∧
        ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → (U s).map (structureMap V h) = U t := by
  obtain ⟨U, hU, hmin⟩ := exists_minimal_spanningFamily (S := S) (M := M) (N := N)
    fun s t h hs ht x hx ↦ hM s t h hs ht ▸ Submodule.mem_map_of_mem hx
  have hsurj : ∀ s t (h : s ≤ t), s ∈ S → t ∈ S → (U s).map (structureMap V h) = U t := by
    let R (t s : P) : Submodule k (V.obj t) := ⨅ h : s ≤ t, (U s).map (structureMap V h)
    have hR {s t : P} (h : s ≤ t) : R t s = (U s).map (structureMap V h) := iInf_pos h
    let U' (t : P) : Submodule k (V.obj t) := U t ⊓ ⨅ (s : P) (_ : s ∈ S), R t s
    have hU' : SpanningFamily S M N U' := by
      refine ⟨fun t ht ↦ ⟨inf_le_left.trans (hU.1 t ht).1, ?_⟩, fun s t h hs ht x hx ↦ ?_⟩
      · obtain ⟨s, hs, hsmin⟩ := exists_min_of_monotoneOn (R := R t) (T := {s | s ∈ S ∧ s ≤ t})
          (fun r hr s hs hrs ↦ by
            rw [hR hr.2, hR hs.2, Submodule.map_le_iff_le_comap]
            intro x hx
            rw [Submodule.mem_comap, ← structureMap_structureMap V hrs hs.2]
            exact Submodule.mem_map_of_mem (hU.2 r s hrs hr.1 hs.1 x hx)) ⟨t, ht, le_rfl⟩
        rw [← hM s t hs.2 hs.1 ht]
        refine (Submodule.map_mono (hU.1 s hs.1).2).trans ?_
        rw [Submodule.map_sup]
        refine sup_le_sup (le_inf ?_ (le_iInf fun r ↦ le_iInf fun hr ↦ ?_)) ?_
        · rintro _ ⟨x, hx, rfl⟩
          exact hU.2 s t hs.2 hs.1 ht x hx
        · by_cases hrt : r ≤ t
          · exact (hR hs.2).ge.trans (hsmin r ⟨hr, hrt⟩)
          · exact le_top.trans (iInf_neg hrt).ge
        · rintro _ ⟨x, hx, rfl⟩
          exact (hN s t hs.2 hs.1 ht x (hNM s hs.1 hx)).2 hx
      · refine ⟨hU.2 s t h hs ht x hx.1, ?_⟩
        simp only [SetLike.mem_coe, Submodule.mem_iInf, R]
        intro r hr hrt
        rcases le_total r s with hrs | hsr
        · have := hx.2
          simp only [SetLike.mem_coe, Submodule.mem_iInf, R] at this
          obtain ⟨y, hy, rfl⟩ := this r hr hrs
          rw [structureMap_structureMap]
          exact Submodule.mem_map_of_mem hy
        · rw [← structureMap_structureMap V hsr hrt]
          exact Submodule.mem_map_of_mem (hU.2 s r hsr hs hr x hx.1)
    intro s t h hs ht
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx ↦ hU.2 s t h hs ht x hx) ?_
    refine (hmin U' hU' (fun t ↦ inf_le_left) t).trans (inf_le_right.trans ?_)
    exact (iInf_le_of_le s (iInf_le_of_le hs (hR h).le))
  refine ⟨U, fun t₀ ht₀ ↦ ⟨(hU.1 t₀ ht₀).1, (hU.1 t₀ ht₀).2, ?_⟩, hsurj⟩
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (U t₀ ⊓ N t₀)
  let U' (s : P) : Submodule k (V.obj s) := U s ⊓ ⨅ h : s ≤ t₀, D.comap (structureMap V h)
  have hU' : SpanningFamily S M N U' := by
    refine ⟨fun s hs ↦ ⟨inf_le_left.trans (hU.1 s hs).1, fun x hx ↦ ?_⟩, fun s t h hs ht x hx ↦ ?_⟩
    · by_cases h : s ≤ t₀
      · obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.1 ((hU.1 s hs).2 hx)
        obtain ⟨m, hm, d, hd, hmd⟩ := Submodule.mem_sup.1
          (hD.sup_eq_top ▸ Submodule.mem_top (x := structureMap V h u))
        obtain ⟨u', hu', rfl⟩ := (hsurj s t₀ h hs ht₀).ge hm.1
        have h1 := (hN s t₀ h hs ht₀ u' ((hU.1 s hs).1 hu')).1 hm.2
        refine Submodule.mem_sup.2 ⟨u - u', ⟨(U s).sub_mem hu hu', ?_⟩, n + u',
          (N s).add_mem hn h1, by abel⟩
        simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap]
        intro _
        rw [map_sub, ← hmd, add_sub_cancel_left]
        exact hd
      · have h1 : U' s = U s := by simp [U', h]
        rw [h1]
        exact (hU.1 s hs).2 hx
    · refine ⟨hU.2 s t h hs ht x hx.1, ?_⟩
      have := hx.2
      simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap] at this ⊢
      intro ht'
      rw [structureMap_structureMap]
      exact this _
  rw [eq_bot_iff]
  intro x hx
  have h1 := ((hmin U' hU' (fun t ↦ inf_le_left) t₀) hx.1).2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap] at h1
  have h2 := h1 le_rfl
  rw [structureMap_refl] at h2
  exact hD.disjoint.le_bot ⟨hx, h2⟩

end Complement

section Filtrations

variable {S : Set P} {s t : P}

theorem exists_range_le_imPlus [IsPointwiseFinite V] (ht : t ∈ S) :
    ∃ s, ∃ h : s ≤ t, s ∈ S ∧ LinearMap.range (structureMap V h) ≤ imPlus V S t := by
  let R (s : P) : Submodule k (V.obj t) := ⨅ h : s ≤ t, LinearMap.range (structureMap V h)
  have hR {s : P} (h : s ≤ t) : R s = LinearMap.range (structureMap V h) := iInf_pos h
  obtain ⟨s, hs, hmin⟩ := exists_min_of_monotoneOn (R := R) (T := {s | s ∈ S ∧ s ≤ t})
    (fun r hr s hs hrs ↦ by
      rw [hR hr.2, hR hs.2]
      rintro _ ⟨x, rfl⟩
      exact ⟨structureMap V hrs x, structureMap_structureMap V hrs hs.2 x⟩) ⟨t, ht, le_rfl⟩
  refine ⟨s, hs.2, hs.1, fun x hx ↦ mem_imPlus.2 fun r hr hrS ↦ ?_⟩
  rw [← hR hr]
  exact hmin r ⟨hrS, hr⟩ ((hR hs.2).ge hx)

theorem mem_kerMinus (ht : t ∈ S) {x : V.obj t} :
    x ∈ kerMinus V S t ↔ ∃ r, ∃ h : t ≤ r, r ∈ S ∧ structureMap V h x = 0 := by
  constructor
  · intro hx
    let K : Submodule k (V.obj t) :=
      { carrier := {x | ∃ r, ∃ h : t ≤ r, r ∈ S ∧ structureMap V h x = 0}
        zero_mem' := ⟨t, le_rfl, ht, map_zero _⟩
        add_mem' := by
          have aux {x y : V.obj t} {r r' : P} (h : t ≤ r) (hrr : r ≤ r') (hr' : r' ∈ S)
              (hx : structureMap V h x = 0) (hy : structureMap V (h.trans hrr) y = 0) :
              ∃ r, ∃ h : t ≤ r, r ∈ S ∧ structureMap V h (x + y) = 0 :=
            ⟨r', h.trans hrr, hr', by
              rw [map_add, hy, ← structureMap_structureMap V h hrr, hx, map_zero, add_zero]⟩
          rintro x y ⟨r, h, hr, hx⟩ ⟨r', h', hr', hy⟩
          rcases le_total r r' with hle | hle
          · exact aux h hle hr' hx hy
          · rw [Set.mem_ofPred_eq, add_comm]
            exact aux h' hle hr hy hx
        smul_mem' := by
          rintro c x ⟨r, h, hr, hx⟩
          exact ⟨r, h, hr, by rw [map_smul, hx, smul_zero]⟩ }
    exact (iSup_le fun r ↦ iSup_le fun h ↦ iSup_le fun hr ↦ fun y hy ↦ ⟨r, h, hr, hy⟩ :
      kerMinus V S t ≤ K) hx
  · rintro ⟨r, h, hr, hx⟩
    exact ker_le_kerMinus h hr hx

theorem map_imPlus [IsPointwiseFinite V] (h : s ≤ t) (hs : s ∈ S) :
    (imPlus V S s).map (structureMap V h) = imPlus V S t := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_imPlus.2 fun r hr hrS ↦ ?_
    rcases le_total r s with hrs | hsr
    · obtain ⟨y, rfl⟩ := mem_imPlus.1 hx r hrs hrS
      exact ⟨y, (structureMap_structureMap V hrs h y).symm⟩
    · exact ⟨structureMap V hsr x, structureMap_structureMap V hsr hr x⟩
  · intro x hx
    obtain ⟨r, hr, hrS, hle⟩ := exists_range_le_imPlus (V := V) hs
    obtain ⟨y, rfl⟩ := mem_imPlus.1 hx r (hr.trans h) hrS
    exact ⟨structureMap V hr y, hle ⟨y, rfl⟩, structureMap_structureMap V hr h y⟩

theorem map_imMinus (hS : S.OrdConnected) (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S) :
    (imMinus V S s).map (structureMap V h) = imMinus V S t := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.2 (iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hrS ↦ ?_)
    rintro _ ⟨x, rfl⟩
    exact range_le_imMinus (hr.trans h) hrS ⟨x, (structureMap_structureMap V hr h x).symm⟩
  · refine iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hrS ↦ ?_
    have hrs : r ≤ s := (le_total r s).resolve_right fun hsr ↦ hrS (hS.out hs ht ⟨hsr, hr⟩)
    rintro _ ⟨x, rfl⟩
    exact ⟨structureMap V hrs x, range_le_imMinus hrs hrS ⟨x, rfl⟩,
      structureMap_structureMap V hrs h x⟩

theorem structureMap_mem_kerPlus_iff (hS : S.OrdConnected) (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S)
    (x : V.obj s) : structureMap V h x ∈ kerPlus V S t ↔ x ∈ kerPlus V S s := by
  simp only [mem_kerPlus, structureMap_structureMap]
  refine ⟨fun hx r hr hrS ↦ hx r ?_ hrS, fun hx r hr hrS ↦ hx r (h.trans hr) hrS⟩
  exact (le_total t r).resolve_right fun hrt ↦ hrS (hS.out hs ht ⟨hr, hrt⟩)

theorem structureMap_mem_kerMinus_iff (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S)
    (x : V.obj s) : structureMap V h x ∈ kerMinus V S t ↔ x ∈ kerMinus V S s := by
  simp only [mem_kerMinus hs, mem_kerMinus ht, structureMap_structureMap]
  constructor
  · exact fun ⟨r, hr, hrS, hx⟩ ↦ ⟨r, h.trans hr, hrS, hx⟩
  · rintro ⟨r, hr, hrS, hx⟩
    rcases le_total r t with hrt | htr
    · exact ⟨t, le_rfl, ht, by
        rw [← structureMap_structureMap V hr hrt, hx, map_zero]⟩
    · exact ⟨r, htr, hrS, hx⟩

theorem map_barPlus [IsPointwiseFinite V] (hS : S.OrdConnected) (h : s ≤ t) (hs : s ∈ S)
    (ht : t ∈ S) : (barPlus V S s).map (structureMap V h) = barPlus V S t := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(map_imPlus h hs).le ⟨x, hx.1, rfl⟩,
      (structureMap_mem_kerPlus_iff hS h hs ht x).2 hx.2⟩
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := (map_imPlus h hs).ge hx.1
    exact ⟨y, ⟨hy, (structureMap_mem_kerPlus_iff hS h hs ht y).1 hx.2⟩, rfl⟩

theorem barMinus_le_barPlus (hS : S.OrdConnected) (ht : t ∈ S) :
    barMinus V S t ≤ barPlus V S t := by
  refine sup_le (inf_le_inf_right _ ?_) (inf_le_inf_left _ ?_)
  · refine iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hrS ↦ ?_
    rintro _ ⟨x, rfl⟩
    refine mem_imPlus.2 fun s hs hsS ↦ ?_
    have hrs : r ≤ s := (le_total r s).resolve_right fun hsr ↦ hrS (hS.out hsS ht ⟨hsr, hr⟩)
    exact ⟨structureMap V hrs x, structureMap_structureMap V hrs hs x⟩
  · intro x hx
    obtain ⟨r, hr, hrS, hx⟩ := (mem_kerMinus ht).1 hx
    refine mem_kerPlus.2 fun u hu huS ↦ ?_
    have hru : r ≤ u := (le_total r u).resolve_right fun hur ↦ huS (hS.out ht hrS ⟨hu, hur⟩)
    rw [← structureMap_structureMap V hr hru, hx, map_zero]

theorem structureMap_mem_barMinus_iff [IsPointwiseFinite V] (hS : S.OrdConnected) (h : s ≤ t)
    (hs : s ∈ S) (ht : t ∈ S) (x : V.obj s) (hx : x ∈ barPlus V S s) :
    structureMap V h x ∈ barMinus V S t ↔ x ∈ barMinus V S s := by
  constructor
  · intro hfx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hfx
    obtain ⟨a', ha', rfl⟩ := (map_imMinus hS h hs ht).ge ha.1
    obtain ⟨b', hb', rfl⟩ := (map_imPlus h hs).ge hb.1
    have ha'' : a' ∈ imMinus V S s ⊓ kerPlus V S s :=
      ⟨ha', (structureMap_mem_kerPlus_iff hS h hs ht a').1 ha.2⟩
    have hb'' : b' ∈ imPlus V S s ⊓ kerMinus V S s :=
      ⟨hb', (structureMap_mem_kerMinus_iff h hs ht b').1 hb.2⟩
    have hd : x - (a' + b') ∈ imPlus V S s ⊓ kerMinus V S s := by
      refine ⟨Submodule.sub_mem _ hx.1 (Submodule.add_mem _ ?_ hb'),
        (mem_kerMinus hs).2 ⟨t, h, ht, by rw [map_sub, map_add, hab, sub_self]⟩⟩
      exact (barMinus_le_barPlus hS hs (Submodule.mem_sup_left ha'')).1
    have : x = (x - (a' + b')) + (a' + b') := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hd)
      (Submodule.add_mem _ (Submodule.mem_sup_left ha'') (Submodule.mem_sup_right hb''))
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨(map_imMinus hS h hs ht).le ⟨a, ha.1, rfl⟩,
        (structureMap_mem_kerPlus_iff hS h hs ht a).2 ha.2⟩)
      (Submodule.mem_sup_right ⟨(map_imPlus h hs).le ⟨b, hb.1, rfl⟩,
        (structureMap_mem_kerMinus_iff h hs ht b).2 hb.2⟩)

/-- For every nonempty interval `S` there are finitely many families of vectors `g j t`, `t ∈ S`,
that are preserved by the structure maps between indices of `S`, vanish after `S`, and form a basis
of a complement of `barMinus V S t` in `barPlus V S t` for every `t ∈ S`. -/
theorem exists_sections [IsPointwiseFinite V] (hS : S.OrdConnected) (hne : S.Nonempty) :
    ∃ (n : ℕ) (g : Fin n → ∀ t, V.obj t),
      (∀ j s t (h : s ≤ t), s ∈ S → t ∈ S → structureMap V h (g j s) = g j t) ∧
      ∀ t ∈ S, (∀ j, g j t ∈ barPlus V S t) ∧
        (∀ c : Fin n → k, ∑ j, c j • g j t ∈ barMinus V S t → c = 0) ∧
        barPlus V S t ≤ Submodule.span k (Set.range fun j ↦ g j t) ⊔ barMinus V S t := by
  obtain ⟨U, hU, hmap⟩ := exists_compatible_complement (V := V) (S := S) (M := barPlus V S)
    (N := barMinus V S) (fun s t h hs ht ↦ map_barPlus hS h hs ht)
    (fun s t h hs ht x hx ↦ structureMap_mem_barMinus_iff hS h hs ht x hx)
    fun t ht ↦ barMinus_le_barPlus hS ht
  have hinj {s t : P} (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S) {x : V.obj s} (hx : x ∈ U s)
      (h0 : structureMap V h x = 0) : x = 0 := by
    have h1 := (structureMap_mem_barMinus_iff hS h hs ht x ((hU s hs).1 hx)).1
      (h0 ▸ Submodule.zero_mem _)
    exact (Submodule.mem_bot k).1 ((hU s hs).2.2 ▸ ⟨hx, h1⟩)
  obtain ⟨t₀, ht₀⟩ := hne
  let b := finBasis k (U t₀)
  -- every vector of `U t₀` extends to a compatible family
  have hext (x : U t₀) : ∃ y : ∀ t, V.obj t, ∀ t ∈ S, y t ∈ U t ∧
      (∀ h : t ≤ t₀, structureMap V h (y t) = x) ∧ ∀ h : t₀ ≤ t, y t = structureMap V h x := by
    have (t : P) : ∃ y : V.obj t, t ∈ S → y ∈ U t ∧
        (∀ h : t ≤ t₀, structureMap V h y = x) ∧ ∀ h : t₀ ≤ t, y = structureMap V h x := by
      by_cases ht : t ∈ S
      · rcases le_total t t₀ with h | h
        · obtain ⟨y, hy, hyx⟩ := (hmap t t₀ h ht ht₀).ge x.2
          refine ⟨y, fun _ ↦ ⟨hy, fun _ ↦ hyx, fun h' ↦ ?_⟩⟩
          rw [← hyx, structureMap_structureMap, structureMap_refl]
        · refine ⟨structureMap V h x, fun _ ↦ ⟨(hmap t₀ t h ht₀ ht).le ⟨x, x.2, rfl⟩, fun h' ↦ ?_,
            fun _ ↦ rfl⟩⟩
          rw [structureMap_structureMap, structureMap_refl]
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose y hy using this
    exact ⟨y, fun t ht ↦ hy t ht⟩
  choose y hy using hext
  have hcomp (x : U t₀) (s t : P) (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S) :
      structureMap V h (y x s) = y x t := by
    rcases le_total t₀ s with h0 | h0
    · rw [(hy x s hs).2.2 h0, (hy x t ht).2.2 (h0.trans h), structureMap_structureMap]
    rcases le_total t₀ t with h1 | h1
    · rw [(hy x t ht).2.2 h1, ← (hy x s hs).2.1 h0, structureMap_structureMap]
    · rw [← sub_eq_zero]
      refine hinj h1 ht ht₀ (Submodule.sub_mem _ ((hmap s t h hs ht).le ⟨_, (hy x s hs).1, rfl⟩)
        (hy x t ht).1) ?_
      rw [map_sub, structureMap_structureMap, (hy x s hs).2.1, (hy x t ht).2.1, sub_self]
  refine ⟨finrank k (U t₀), fun j ↦ y (b j), fun j ↦ hcomp (b j), fun t ht ↦
    ⟨fun j ↦ (hU t ht).1 (hy _ t ht).1, fun c hc ↦ ?_, ?_⟩⟩
  · have h1 : ∑ j, c j • y (b j) t = 0 := (Submodule.mem_bot k).1 ((hU t ht).2.2 ▸
      ⟨Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hy _ t ht).1, hc⟩)
    have h2 : ∑ j, c j • b j = 0 := by
      apply Subtype.ext
      rcases le_total t t₀ with h | h
      · have := congrArg (structureMap V h) h1
        simpa [(hy _ t ht).2.1 h] using this
      · refine hinj h ht₀ ht (∑ j, c j • b j).2 ?_
        simpa [(hy _ t ht).2.2 h] using h1
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h2)
  · refine (hU t ht).2.1.trans (sup_le_sup_right ?_ _)
    intro x hx
    have key (z : U t₀) (hz : ∀ h : t ≤ t₀, structureMap V h x = z)
        (hz' : ∀ h : t₀ ≤ t, x = structureMap V h z) : x = ∑ j, b.repr z j • y (b j) t := by
      have h3 : ∑ j, b.repr z j • (b j : V.obj t₀) = z := by
        have := congrArg (U t₀).subtype (b.sum_repr z)
        rwa [map_sum] at this
      rcases le_total t t₀ with h | h
      · rw [← sub_eq_zero]
        refine hinj h ht ht₀ (Submodule.sub_mem _ hx (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hy _ t ht).1)) ?_
        rw [map_sub, hz h, map_sum, sub_eq_zero]
        simp only [map_smul, (hy _ t ht).2.1 h, h3]
      · rw [hz' h]
        simp only [(hy _ t ht).2.2 h, ← map_smul, ← map_sum, h3]
    have hspan (z : U t₀) (h : x = ∑ j, b.repr z j • y (b j) t) :
        x ∈ Submodule.span k (Set.range fun j ↦ y (b j) t) := by
      rw [h]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rcases le_total t t₀ with h | h
    · refine hspan ⟨structureMap V h x, (hmap t t₀ h ht ht₀).le ⟨x, hx, rfl⟩⟩ (key _ (fun _ ↦ rfl)
        fun h' ↦ ?_)
      rw [structureMap_structureMap, structureMap_refl]
    · obtain ⟨z, hz, rfl⟩ := (hmap t₀ t h ht₀ ht).ge hx
      refine hspan ⟨z, hz⟩ (key _ (fun h' ↦ ?_) fun _ ↦ rfl)
      rw [structureMap_structureMap, structureMap_refl]

end Filtrations

section Main

variable {ι : Type*} {I : ι → Set P} {t : P}

/-- Vectors that belong to bars and are independent modulo `barMinus` for every bar are linearly
independent. -/
private theorem linearIndependent_of_bars {x : ι → V.obj t}
    (hx : ∀ a, x a ∈ barPlus V (I a) t)
    (hI : ∀ a, (I a).OrdConnected) (ht : ∀ a, t ∈ I a)
    (hind : ∀ (S : Set P) (F : Finset ι) (c : ι → k), (∀ a ∈ F, I a = S) →
      ∑ a ∈ F, c a • x a ∈ barMinus V S t → ∀ a ∈ F, c a = 0) :
    LinearIndependent k x := by
  rw [linearIndependent_iff']
  intro F c hsum
  by_contra hne
  push Not at hne
  obtain ⟨a', ha', hca'⟩ := hne
  -- among the bars with nonzero coefficient, choose one that begins last, and among these one that
  -- ends last
  obtain ⟨a₀, ha₀, hmin⟩ := (F.filter fun a ↦ c a ≠ 0).exists_minimalFor (fun a ↦ I a ∩ Iic t)
    ⟨a', Finset.mem_filter.2 ⟨ha', hca'⟩⟩
  obtain ⟨a₁, ha₁, hmax⟩ := ((F.filter fun a ↦ c a ≠ 0).filter
    fun a ↦ I a ∩ Iic t = I a₀ ∩ Iic t).exists_maximalFor (fun a ↦ I a ∩ Ici t)
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, rfl⟩⟩
  obtain ⟨ha₁, h01⟩ := Finset.mem_filter.1 ha₁
  obtain ⟨ha₁F, hca₁⟩ := Finset.mem_filter.1 ha₁
  set S := I a₁ with hS
  have hSt : t ∈ S := ht a₁
  let W : Submodule k (V.obj t) := imMinus V S t ⊔ imPlus V S t ⊓ kerMinus V S t
  have hother : ∀ a ∈ F, I a ≠ S → c a • x a ∈ W := by
    intro a ha haS
    by_cases hca : c a = 0
    · rw [hca, zero_smul]; exact W.zero_mem
    refine W.smul_mem _ ?_
    have haF : a ∈ F.filter fun a ↦ c a ≠ 0 := Finset.mem_filter.2 ⟨ha, hca⟩
    by_cases hD : ∃ s ∈ I a ∩ Iic t, s ∉ I a₀ ∩ Iic t
    · obtain ⟨s, hs, hs'⟩ := hD
      have hsS : s ∉ S := fun h ↦ hs' (h01 ▸ ⟨h, hs.2⟩)
      exact Submodule.mem_sup_left (range_le_imMinus hs.2 hsS (mem_imPlus.1 (hx a).1 s hs.2 hs.1))
    · push Not at hD
      have hDeq : I a ∩ Iic t = I a₀ ∩ Iic t := Subset.antisymm hD (hmin haF hD)
      have hE : ∃ r ∈ S ∩ Ici t, r ∉ I a ∩ Ici t := by
        by_contra hE
        push Not at hE
        have hEeq : S ∩ Ici t = I a ∩ Ici t :=
          Subset.antisymm hE (hmax (Finset.mem_filter.2 ⟨haF, hDeq⟩) hE)
        refine haS (Set.ext fun r ↦ ?_)
        rcases le_total r t with h | h
        · have := Set.ext_iff.1 (hDeq.trans h01.symm) r
          simpa [h] using this
        · have := Set.ext_iff.1 hEeq r
          simpa [h] using this.symm
      obtain ⟨r, hr, hr'⟩ := hE
      refine Submodule.mem_sup_right ⟨mem_imPlus.2 fun s hs hsS ↦ mem_imPlus.1 (hx a).1 s hs ?_,
        ker_le_kerMinus hr.2 hr.1 (LinearMap.mem_ker.2
          (mem_kerPlus.1 (hx a).2 r hr.2 fun h ↦ hr' ⟨h, hr.2⟩))⟩
      exact ((hDeq.trans h01.symm).ge ⟨hsS, hs⟩).1
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun a ↦ I a = S) fun a ↦ c a • x a
  rw [hsum] at hsplit
  have h1 : ∑ a ∈ F with I a = S, c a • x a ∈ W := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact W.neg_mem (Submodule.sum_mem _ fun a ha ↦
      hother a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
  have h2 : ∑ a ∈ F with I a = S, c a • x a ∈ barPlus V S t :=
    Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ((Finset.mem_filter.1 ha).2 ▸ hx a)
  have h3 : ∑ a ∈ F with I a = S, c a • x a ∈ barMinus V S t := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
    have hv' := barMinus_le_barPlus (hI a₁) hSt (Submodule.mem_sup_right hv)
    rw [← huv] at h2 ⊢
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨hu, ?_⟩) (Submodule.mem_sup_right hv)
    have := Submodule.sub_mem _ h2.2 hv'.2
    rwa [add_sub_cancel_right] at this
  exact hca₁ (hind S _ c (fun a ha ↦ (Finset.mem_filter.1 ha).2) h3 a₁
    (Finset.mem_filter.2 ⟨ha₁F, rfl⟩))

/-- A subspace that contains a complement of `barMinus V S t` in `barPlus V S t` for every interval
`S` that contains `t` is the whole space. -/
private theorem eq_top_of_barPlus_le [IsPointwiseFinite V] (U : Submodule k (V.obj t))
    (hU : ∀ S : Set P, S.OrdConnected → t ∈ S → barPlus V S t ≤ U ⊔ barMinus V S t) : U = ⊤ := by
  by_contra hne
  let R (s : P) : Submodule k (V.obj t) := ⨅ h : s ≤ t, LinearMap.range (structureMap V h)
  have hR {s : P} (h : s ≤ t) : R s = LinearMap.range (structureMap V h) := iInf_pos h
  let K (r : P) : Submodule k (V.obj t) := ⨆ h : t ≤ r, LinearMap.ker (structureMap V h)
  have hK {r : P} (h : t ≤ r) : K r = LinearMap.ker (structureMap V h) := iSup_pos h
  have hRmono : MonotoneOn R (Iic t) := fun r hr s hs hrs ↦ by
    rw [hR hr, hR hs]
    rintro _ ⟨x, rfl⟩
    exact ⟨structureMap V hrs x, structureMap_structureMap V hrs hs x⟩
  have hKmono : MonotoneOn K (Ici t) := fun r hr s hs hrs ↦ by
    rw [hK hr, hK hs]
    intro x hx
    rw [LinearMap.mem_ker, ← structureMap_structureMap V hr hrs, LinearMap.mem_ker.1 hx, map_zero]
  let D : Set P := {s | s ≤ t ∧ ¬ R s ≤ U}
  have htD : t ∈ D := ⟨le_rfl, fun h ↦ hne (top_unique fun x _ ↦ h ((hR le_rfl).ge
    ⟨x, structureMap_refl V t x⟩))⟩
  obtain ⟨s₀, hs₀, hs₀min⟩ := exists_min_of_monotoneOn
    (hRmono.mono (show D ⊆ Iic t from fun s hs ↦ hs.1)) ⟨t, htD⟩
  let E : Set P := {r | t ≤ r ∧ R s₀ ⊓ K r ≤ U}
  have htE : t ∈ E := by
    refine ⟨le_rfl, inf_le_right.trans ((hK le_rfl).le.trans fun x hx ↦ ?_)⟩
    rw [LinearMap.mem_ker, structureMap_refl] at hx
    exact hx ▸ U.zero_mem
  have hDup {s r : P} (hs : s ∈ D) (hsr : s ≤ r) (hr : r ≤ t) : r ∈ D :=
    ⟨hr, fun h ↦ hs.2 ((hRmono hs.1 hr hsr).trans h)⟩
  have hEdown {s r : P} (hs : s ∈ E) (hrs : r ≤ s) (hr : t ≤ r) : r ∈ E :=
    ⟨hr, (inf_le_inf_left _ (hKmono hr hs.1 hrs)).trans hs.2⟩
  let S := D ∪ E
  have hSD {s : P} (hs : s ∈ S) (h : s ≤ t) : s ∈ D := by
    rcases hs with hs | hs
    · exact hs
    · exact le_antisymm h hs.1 ▸ htD
  have hSE {s : P} (hs : s ∈ S) (h : t ≤ s) : s ∈ E := by
    rcases hs with hs | hs
    · exact le_antisymm hs.1 h ▸ htE
    · exact hs
  have htS : t ∈ S := Or.inl htD
  have hSconn : S.OrdConnected := by
    refine ⟨fun a ha b hb r hr ↦ ?_⟩
    rcases le_total r t with h | h
    · exact Or.inl (hDup (hSD ha (hr.1.trans h)) hr.1 h)
    · exact Or.inr (hEdown (hSE hb (h.trans hr.2)) hr.2 h)
  have him : imPlus V S t = R s₀ := by
    apply le_antisymm
    · intro x hx
      exact (hR hs₀.1).ge (mem_imPlus.1 hx s₀ hs₀.1 (Or.inl hs₀))
    · refine fun x hx ↦ mem_imPlus.2 fun s hs hsS ↦ (hR hs).le (hs₀min s (hSD hsS hs) hx)
  have hminus : barMinus V S t ≤ U := by
    refine sup_le (inf_le_left.trans ?_) ?_
    · refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hsS ↦ ?_
      rw [← hR hs]
      by_contra h
      exact hsS (Or.inl ⟨hs, h⟩)
    · rintro x ⟨hx, hx'⟩
      obtain ⟨r, hr, hrS, h0⟩ := (mem_kerMinus htS).1 hx'
      exact (hSE hrS hr).2 ⟨him ▸ hx, (hK hr).ge h0⟩
  have hplus : barPlus V S t ≤ U := (hU S hSconn htS).trans (sup_le le_rfl hminus)
  by_cases hT : ({r | t ≤ r ∧ r ∉ S} : Set P).Nonempty
  · obtain ⟨r₀, hr₀, hr₀min⟩ := exists_min_of_monotoneOn
      (hKmono.mono (show {r | t ≤ r ∧ r ∉ S} ⊆ Ici t from fun r hr ↦ hr.1)) hT
    refine hr₀.2 (Or.inr ⟨hr₀.1, fun x hx ↦ hplus ⟨him ▸ hx.1, mem_kerPlus.2 fun r hr hrS ↦ ?_⟩⟩)
    exact (hK hr).le (hr₀min r ⟨hr, hrS⟩ hx.2)
  · refine hs₀.2 fun x hx ↦ hplus ⟨him ▸ hx, mem_kerPlus.2 fun r hr hrS ↦ ?_⟩
    exact absurd ⟨r, hr, hrS⟩ hT

/-- The nonempty intervals of a linear order. -/
abbrev Interval (P : Type*) [LinearOrder P] : Type _ := {S : Set P // S.OrdConnected ∧ S.Nonempty}

private theorem exists_decomposition [IsPointwiseFinite V] :
    ∃ n : Interval P → ℕ,
      Nonempty (IntervalDecomposition V fun a : Σ S : Interval P, Fin (n S) ↦ (a.1 : Set P)) := by
  choose n g hg hg' using fun S : Interval P ↦ exists_sections (V := V) S.2.1 S.2.2
  refine ⟨n, ⟨?_⟩⟩
  let A (t : P) := {a : Σ S : Interval P, Fin (n S) // t ∈ (a.1 : Set P)}
  let x (t : P) (a : A t) : V.obj t := g a.1.1 a.1.2 t
  have hx (t : P) (a : A t) : x t a ∈ barPlus V (a.1.1 : Set P) t := (hg' a.1.1 t a.2).1 a.1.2
  have hli (t : P) : LinearIndependent k (x t) := by
    refine linearIndependent_of_bars (I := fun a : A t ↦ (a.1.1 : Set P)) (hx t)
      (fun a ↦ a.1.1.2.1) (fun a ↦ a.2) fun S F c hF hsum a ha ↦ ?_
    have ht : t ∈ S := hF a ha ▸ a.2
    let T : Interval P := a.1.1
    have hT : (T : Set P) = S := hF a ha
    subst hT
    let emb (j : Fin (n T)) : A t := ⟨⟨T, j⟩, ht⟩
    have hemb : Function.Injective emb := fun i j hij ↦
      sigma_mk_injective (β := fun S : Interval P ↦ Fin (n S)) (congrArg Subtype.val hij)
    let c' (j : Fin (n T)) : k := if emb j ∈ F then c (emb j) else 0
    have hsum' : ∑ b ∈ F, c b • x t b = ∑ j, c' j • g T j t := by
      have h1 : F = (Finset.univ.filter fun j ↦ emb j ∈ F).map ⟨emb, hemb⟩ := by
        ext b
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨fun hb ↦ ?_, fun ⟨j, hj, hjb⟩ ↦ hjb ▸ hj⟩
        obtain ⟨⟨T', j⟩, hb'⟩ := b
        obtain rfl : T' = T := Subtype.ext (hF _ hb)
        exact ⟨j, hb, rfl⟩
      conv_lhs => rw [h1]
      rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : emb j ∈ F <;> simp [c', h, emb, x]
    have h0 := (hg' T t ht).2.1 c' (hsum' ▸ hsum)
    have h1 := congrFun h0 a.1.2
    have h2 : emb a.1.2 = a := rfl
    simpa [c', h2, ha] using h1
  have hsp (t : P) : ⊤ ≤ Submodule.span k (Set.range (x t)) := by
    refine (eq_top_of_barPlus_le _ fun S hS ht ↦ ?_).ge
    refine ((hg' ⟨S, hS, t, ht⟩ t ht).2.2).trans (sup_le_sup_right (Submodule.span_mono ?_) _)
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨⟨⟨S, hS, t, ht⟩, j⟩, ht⟩, rfl⟩
  exact
    { basis t := Basis.mk (hli t) (hsp t)
      map_basis_of_mem h a hs ht := by
        rw [Basis.mk_apply, Basis.mk_apply]
        exact hg a.1 a.2 _ _ h hs ht
      map_basis_of_notMem h a hs ht := by
        rw [Basis.mk_apply]
        exact mem_kerPlus.1 (hx _ ⟨a, hs⟩).2 _ h ht }

variable (V)

/-- The multiplicity of the interval `S` in a persistence module: the dimension of the quotient
`BarQuotient V S t` for an index `t ∈ S`. For a pointwise finite-dimensional module this is the
number of bars equal to `S`, and it does not depend on `t` (`barMultiplicity_eq`). -/
def barMultiplicity (S : Interval P) : ℕ := finrank k (BarQuotient V (S : Set P) S.2.2.some)

/-- The index set of the canonical barcode of a pointwise finite-dimensional persistence module. -/
abbrev BarIndex : Type _ := Σ S : Interval P, Fin (barMultiplicity V S)

/-- The canonical barcode of a pointwise finite-dimensional persistence module: the family that
contains every nonempty interval `S` as often as the multiplicity `barMultiplicity V S` says. -/
def barcode (a : BarIndex V) : Set P := a.1

/-- **Crawley-Boevey's theorem**: every pointwise finite-dimensional persistence module over a
field, indexed by a linear order, is a direct sum of interval modules. Theorem 1.1 of
W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*
(arXiv:1210.0819); for all linear orders it is a theorem of M. B. Botnan and W. Crawley-Boevey,
*Decomposition of persistence modules* (arXiv:1811.08946). -/
theorem exists_intervalDecomposition [IsPointwiseFinite V] :
    Nonempty (IntervalDecomposition V (barcode V)) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_decomposition (V := V)
  have hn (S : Interval P) : n S = barMultiplicity V S := by
    rw [barMultiplicity, D.finrank_barQuotient S.2.2.some_mem, ← Nat.card_coe_set_eq]
    have e : Fin (n S) ≃ {a : Σ S : Interval P, Fin (n S) | (a.1 : Set P) = S} :=
      { toFun j := ⟨⟨S, j⟩, rfl⟩
        invFun a := Fin.cast (congrArg n (Subtype.ext a.2)) a.1.2
        left_inv j := rfl
        right_inv := by
          rintro ⟨⟨T, j⟩, hT⟩
          obtain rfl : T = S := Subtype.ext hT
          rfl }
    rw [← Nat.card_congr e, Nat.card_fin]
  exact ⟨D.reindex (Equiv.sigmaCongrRight fun S ↦ finCongr (hn S)) fun a ↦ rfl⟩

/-- An interval decomposition of a pointwise finite-dimensional persistence module with its
canonical barcode. -/
def intervalDecomposition [IsPointwiseFinite V] : IntervalDecomposition V (barcode V) :=
  (exists_intervalDecomposition V).some

instance (a : BarIndex V) : (barcode V a).OrdConnected := a.1.2.1

theorem barcode_nonempty (a : BarIndex V) : (barcode V a).Nonempty := a.1.2.2

variable {V}

/-- The multiplicity of an interval is the number of the bars equal to it, in every interval
decomposition. -/
theorem IntervalDecomposition.ncard_eq_barMultiplicity {A : Type*} {I : A → Set P}
    (D : IntervalDecomposition V I) (S : Interval P) :
    {a | I a = S}.ncard = barMultiplicity V S :=
  (D.finrank_barQuotient S.2.2.some_mem).symm

/-- The multiplicity of `S` can be computed at every index `t ∈ S`. -/
theorem barMultiplicity_eq [IsPointwiseFinite V] (S : Interval P) (ht : t ∈ (S : Set P)) :
    barMultiplicity V S = finrank k (BarQuotient V (S : Set P) t) := by
  rw [(intervalDecomposition V).finrank_barQuotient ht,
    (intervalDecomposition V).ncard_eq_barMultiplicity]

theorem barMultiplicity_eq_of_iso [IsPointwiseFinite V] {W : P ⥤ ModuleCat.{v} k} (e : V ≅ W) :
    barMultiplicity V = barMultiplicity W :=
  funext fun S ↦ by
    rw [← (intervalDecomposition V).ncard_eq_barMultiplicity,
      ← ((intervalDecomposition V).ofIso e).ncard_eq_barMultiplicity]

/-- Two pointwise finite-dimensional persistence modules over a linear order are isomorphic if and
only if every interval has the same multiplicity in both. -/
theorem nonempty_iso_iff_barMultiplicity_eq [IsPointwiseFinite V] {W : P ⥤ ModuleCat.{v} k}
    [IsPointwiseFinite W] : Nonempty (V ≅ W) ↔ barMultiplicity V = barMultiplicity W := by
  refine ⟨fun ⟨e⟩ ↦ barMultiplicity_eq_of_iso e, fun h ↦ ⟨?_⟩⟩
  exact ((intervalDecomposition V).reindex (J := barcode W)
    (Equiv.sigmaCongrRight fun S ↦ finCongr (congrFun h S)) fun a ↦ rfl).iso
      (intervalDecomposition W)

/-- Every pointwise finite-dimensional persistence module is isomorphic to the direct sum of the
interval modules of its barcode. -/
theorem nonempty_iso_barcodeModule {k P : Type u} [Field k] [LinearOrder P]
    (V : P ⥤ ModuleCat.{u} k) [IsPointwiseFinite V] : Nonempty (V ≅ barcodeModule k (barcode V)) :=
  nonempty_intervalDecomposition_iff.1 (exists_intervalDecomposition V)

/-- The type `A` case: the canonical barcode of a persistence module over a finite linear order is
finite. -/
instance finite_barIndex [Finite P] : Finite (BarIndex V) := by
  have := Fintype.ofFinite (Interval P)
  infer_instance

end Main

end TopComb.PersistenceModules

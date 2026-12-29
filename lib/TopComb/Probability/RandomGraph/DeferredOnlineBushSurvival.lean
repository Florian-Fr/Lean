module

public import TopComb.Probability.RandomGraph.DeferredActualRootBush

@[expose] public section

/-! # Ordinary downward bushes force iid-address survival

The words recorded by actual ridge tests give the parent count and the
child-group and child-position coordinates. An ordinary bush of positive
depth therefore survives in the regular array attached to its root word.
-/

noncomputable section

open Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Induction on the actual downward bush. Every address in the regular
subtree decodes to the root word followed by its local path, and uses the
primary query tag. No genealogy or independence assumption is needed
for this deterministic implication. -/
theorem onlineBush_regular_survival {G : SimpleGraph V} {d D S L R : ℕ}
    {root A : Finset V} {C : ArrivalRanks G d root A}
    {X : OnlineCountLabels V d} {tested : Finset (Finset V)}
    (fallback : DRidge d V) (hd : 0 < d)
    (hAgree : ArrivalAddressAgreement C X tested)
    (hbound : ∀ q w, X.labels.labels q = some w → FiniteRidgeWordBound S D d (L+1) w)
    (upper : TaggedRidgeAddress S D d (L+R+1) → ℕ)
    (hdom : ∀ q ∈ tested, ∀ a : FiniteRidgeAddress S D d (L+R+1),
      X.labels.labels q = some (finiteRidgeDecode S D d (L+R+1) a) →
      X.counts q ≤ upper (a,false))
    (t : ℕ) (q : DRidge d V) (w : RidgeWord d)
    (hlabel : X.labels.labels q.val = some w)
    (e : RegularPoissonAddress D d t → TaggedRidgeAddress S D d (L+R+1))
    (htag : ∀ b, (e b).2 = false)
    (hdecode : ∀ b, finiteRidgeDecode S D d (L+R+1) (e b).1 =
      (w.1,w.2 ++ (regularAddressList D d t b).map finiteRidgeLetter))
    (hbush : DownwardBush C.ordinary (C.ordinaryParent fallback)
      (C.ordinaryCreated fallback) t q) :
    regularPoissonSurvives D d t (fun b => upper (e b)) := by
  induction t generalizing q w with
  | zero => trivial
  | succ t ih =>
    obtain ⟨f,hf,hpar,hchildren⟩ := hbush
    have hp : C.actualParent f hf = q := by
      simpa [ArrivalRanks.ordinaryParent,hf] using hpar
    obtain ⟨ht,a,k,ha,hk,hchild⟩ := hAgree.ordinary_has_address f hf
    have haw : a = w := Option.some.inj (ha.symm.trans (by rw [hp]; exact hlabel))
    subst a
    let j₀ : Fin d := ⟨0,hd⟩
    have hkD : k < D := (hbound _ _ (hchild j₀)).2.2 (k,j₀) (by simp)
    let slot : Fin D := ⟨k,hkD⟩
    refine ⟨slot,?_,fun j => ?_⟩
    · have he : finiteRidgeDecode S D d (L+R+1) (e none).1 = w := by
        simpa [regularAddressList] using hdecode none
      have hcount := hdom _ ht (e none).1 (by rw [he]; exact ha)
      have htag' : ((e none).1,false) = e none := Prod.ext rfl (htag none).symm
      rw [htag'] at hcount
      exact hk.trans_le hcount
    · apply ih (C.actualCreated f hf j) (w.1,w.2 ++ [(k,j)]) (hchild j)
        (fun b => e (some (slot,j,b))) (fun b => htag (some (slot,j,b)))
      · intro b
        simpa [regularAddressList,finiteRidgeLetter,slot,List.append_assoc] using
          hdecode (some (slot,j,b))
      · simpa [ArrivalRanks.ordinaryCreated,hf] using hchildren j

/-- The complete deterministic interface used by the actual fixed-root
probability argument, for positive ridge dimension. -/
theorem actualOnlineBushWitness (V : Type) [DecidableEq V] :
    ActualOnlineBushWitness V := by
  intro G d D S L R root A C X tested fallback hd hR hAgree hbound upper hdom hbad
  obtain ⟨q,hbush⟩ := hbad
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hR)
  have hbush' := hbush
  obtain ⟨f,hf,hpar,_⟩ := hbush'
  have hp : C.actualParent f hf = q := by
    simpa [ArrivalRanks.ordinaryParent,hf] using hpar
  obtain ⟨_,w,_,hw,_,_⟩ := hAgree.ordinary_has_address f hf
  rw [hp] at hw
  let r := finiteRidgeEncodeBounded S D d (L+1) w (hbound _ _ hw)
  have hr : finiteRidgeDecode S D d (L+1) r = w :=
    finiteRidgeDecode_encodeBounded S D d (L+1) w (hbound _ _ hw)
  refine ⟨r,onlineBush_regular_survival fallback hd hAgree hbound upper hdom _ q w hw
    (taggedSubtreeEmbedding S D d L (t+1) r) (fun _ => rfl) ?_ hbush⟩
  intro b
  rw [← hr]
  simp [taggedSubtreeEmbedding,finiteRidgeDecode,regularPrefixEmbedding,
    regularAddressList_ofList,List.map_append]

end TopComb.RandomGraph

{-# OPTIONS --safe --cubical #-}
{-
  A ⋀ S¹ ≃ Susp A  (overview.md §3.5, `SmashS1`).

  Assembled from library pieces:
    A ⋀ S¹  ≃  S¹ ⋀ A            (⋀CommIso)
            ≃  Susp∙ Bool* ⋀ A   (S¹ ≃ Susp Bool, lifted)
            ≃  Susp (Bool*∙ ⋀ A) (SuspSmashCommIso)
            ≃  Susp A            (smash unit ⋀lIdIso, suspended)

  Stated for A : Pointed₀ — every use in this development lives in Type₀
  (the smash-unit infrastructure in the library is single-universe).
-}
module Untruncated.SmashS1 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.SmashProduct.SymmetricMonoidal

-- S¹ as the suspension of the (lifted) booleans, pointed
S¹≃∙SuspBool* : S₊∙ 1 ≃∙ Susp∙ (Bool* {ℓ-zero})
S¹≃∙SuspBool* =
  compEquiv S¹≃SuspBool (congSuspEquiv LiftEquiv) , refl

⋀S¹Iso : (A : Pointed₀) → Iso (A ⋀ S₊∙ 1) (Susp (typ A))
⋀S¹Iso A =
  compIso ⋀CommIso
    (compIso (equivToIso (⋀≃ S¹≃∙SuspBool* (idEquiv∙ A)))
      (compIso SuspSmashCommIso
        (congSuspIso ⋀lIdIso)))

⋀S¹≃∙ : (A : Pointed₀) → (A ⋀∙ S₊∙ 1) ≃∙ Susp∙ (typ A)
⋀S¹≃∙ A = isoToEquiv (⋀S¹Iso A) , refl

# Grant commitment binding proof tree

- **Generic constructive collision reduction — checked.**
  `opening-or-collision` compares canonical encodings of one fixed layout.
  Equal encoded bytes give equal openings; unequal bytes with equal digests
  are an explicit collision.
- **Spent commitments — checked.** `spent-openings-or-collision` compares
  the call and stored openings. A bounded total and canonical salts are
  required.
- **Object commitments — checked.** `object-openings-or-collision`
  compares the call's fields to the intended policy. Recipient-kind agreement
  is numeric.
- **Present-caller commitments — checked.** `caller-openings-or-collision`
  compares canonical present-address openings. The source guard rejects a
  zero digest for a present caller; the unrestricted sentinel is not hashed.
- **Cumulative spend or collision — checked.**
  `cumulative-spend-or-collision` applies the spent reduction to an accepted
  call's opening and derives the previous-spend bound from the source guard.
- **Semantic scope or collision — checked.** `scope-enforced-or-collision`
  uses the actual admitted object and caller openings. An object collision
  names their encodings. A caller collision includes the observed address and
  the evidence that it is the contract caller.
- **Accepted execution integration — checked.**
  `evidence-scope-or-collision` connects the intended witness to the record
  read by the call. `runtime-grant-scope-or-collision` also consumes a checked
  runtime withdrawal and returns its grant evidence.
- **Canonicality from ABI admission — open.** The collision alternatives
  require explicit canonicality of the relevant fields.
- **History accounting or collision — open.** The checked spent theorem
  compares one pair; it does not track openings over adaptive histories.
- **Native hash correspondence — assumed.** `EncodesThenHashes` relates a
  successful primitive result to the byte hash for canonical fixed-layout
  openings. It is not proved for the native serializer or SHA-256.
- **Computational security — open.** The constructive collision witness is
  not a collision-resistance game or probability bound.

All checked source reductions are conditional on the `EncodesThenHashes`
assumptions for their layouts. Agreement corollaries additionally exclude a
collision for the compared pair; the collision-alternative theorems do not.
The artificial hash in `Passport.CommitmentBindingExamples` demonstrates
branches of the proof and is not evidence of a SHA-256 collision.

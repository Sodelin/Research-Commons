import RuleReplayFlatIntegration0731

#check BlindB9T5.closed
#check BlindK7Q3.closed
#check BlindB9T5.nested
#check BlindK7Q3.nested
#check BlindB9T5.bridge
#check LabBits.binary
#check LabBits.binaryB
#check BlindK7Q3.Open.Model.openExact
#check RuleReplay0731.replay_iff_rulepack

#print axioms BlindB9T5.closed
#print axioms BlindK7Q3.closed
#print axioms LabBits.binary
#print axioms RuleReplay0731.replay_iff_rulepack

example : BlindB9T5.J (.P (.S (.S .e)) (.S (.S .e))) (.S (.S (.S (.S .e)))) := BlindB9T5.closed
example : BlindK7Q3.J (.A (.S (.S .Z)) (.S (.S .Z))) (.S (.S (.S (.S .Z)))) := BlindK7Q3.closed
example : ¬ RewriteTransport0720.Cert (.a .z (.v 0)) (.v 0) :=
  RewriteTransport0720.rejects_open_left_identity

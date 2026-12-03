import PilotMarkedMassScan

namespace UnifiedSievePilot

/- Band 0: 83 through 83, 1 primes, reciprocal ticks 1219512195122. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band0 :
    markedGateSample 79 3803173215 3798278998 =
      ⟨157615141020185557621643673600, 86973814451310840961302528000, 158784515464490535267265727692800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 1: 89 through 89, 1 primes, reciprocal ticks 1136363636364. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band1 :
    markedGateSample 79 3788218049 3783246528 =
      ⟨157608520004573652016300032000, 86949824470525044254048256000, 153384224828080774669575546470400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 2: 97 through 97, 1 primes, reciprocal ticks 1041666666667. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band2 :
    markedGateSample 79 3769774807 3764707952 =
      ⟨157600485394041862073076940800, 86919241225978035110412288000, 147169254909285447054571811635200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 3: 101 through 107, 3 primes, reciprocal ticks 2923788383279. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band3 :
    markedGateSample 79 3761116239 3743575525 =
      ⟨157596748494951128759952998400, 86883276680078682720043008000, 144347201296413819471421400678400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 4: 109 through 113, 2 primes, reciprocal ticks 1818783068784. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band4 :
    markedGateSample 79 3744782970 3731824721 =
      ⟨157589135760390990961626316800, 86861034890748047026814976000, 138943385840602951465710492057600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 5: 127 through 127, 1 primes, reciprocal ticks 793650793651. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band5 :
    markedGateSample 79 3712034051 3706668730 =
      ⟨157573577350826501205196800000, 86811833336065724273393664000, 128721177242557855740820507852800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 6: 131 through 137, 2 primes, reciprocal ticks 1504524886879. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band6 :
    markedGateSample 79 3705389475 3690344405 =
      ⟨157569967455772152583972454400, 86779649854440242991857664000, 126553711731931573216018956288000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 7: 139 through 149, 2 primes, reciprocal ticks 1400313356836. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band7 :
    markedGateSample 79 3692688251 3672260110 =
      ⟨157563947728087860695216947200, 86741974788553484964200448000, 122978768159475156916496026828800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 8: 151 through 157, 2 primes, reciprocal ticks 1307692307693. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band8 :
    markedGateSample 79 3674945397 3660995949 =
      ⟨157554460144248339502478131200, 86717312073769156326457344000, 117586071327457056553988574412800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 9: 163 through 173, 3 primes, reciprocal ticks 1801088938011. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band9 :
    markedGateSample 79 3658560060 3640094422 =
      ⟨157546014625102727150095564800, 86670641616180570830536704000, 112986702285849469946293125120000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 10: 179 through 191, 3 primes, reciprocal ticks 1643669097839. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band10 :
    markedGateSample 79 3638496721 3618775914 =
      ⟨157535742697541894847135744000, 86618044831775896898371584000, 107653269031151292932410677657600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 11: 193 through 199, 3 primes, reciprocal ticks 1536087920018. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band11 :
    markedGateSample 79 3622361220 3609938655 =
      ⟨157526818305073128711113932800, 86595621905093267686293504000, 103239045374519333878025630515200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 12: 211 through 223, 2 primes, reciprocal ticks 926640926642. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band12 :
    markedGateSample 79 3603255168 3585414221 =
      ⟨157516822110843009868470681600, 86531303771682761301295104000, 98532171331677056196894995251200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 13: 227 through 241, 5 primes, reciprocal ticks 2148943583989. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band13 :
    markedGateSample 79 3587593740 3568695469 =
      ⟨157507928851694520643839590400, 86483578808703522685059072000, 94549928211648533678117407948800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 14: 251 through 263, 3 primes, reciprocal ticks 1172304389313. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band14 :
    markedGateSample 79 3566058938 3549880673 =
      ⟨157496038088232047776137216000, 86429588817559150175846400000, 89496481683849459760247183769600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 15: 269 through 283, 5 primes, reciprocal ticks 1817576325532. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band15 :
    markedGateSample 79 3551218904 3534095003 =
      ⟨157487449412511125499484569600, 86384690689209236434059264000, 86040494603007945170731558502400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 16: 293 through 313, 4 primes, reciprocal ticks 1312356604721. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band16 :
    markedGateSample 79 3532907091 3512394316 =
      ⟨157477022819857540773524275200, 86318693104323745488568320000, 82001623439305584279728160768000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 17: 317 through 337, 3 primes, reciprocal ticks 917105046854. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band17 :
    markedGateSample 79 3516037761 3496482246 =
      ⟨157467096417793165193104588800, 86266685289442080135315456000, 78316163957126305560236182732800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 18: 347 through 367, 5 primes, reciprocal ticks 1413018224627. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band18 :
    markedGateSample 79 3496662786 3478115044 =
      ⟨157456098229272642743795712000, 86203614521205987777183744000, 74368967508895683758033417011200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 19: 373 through 401, 6 primes, reciprocal ticks 1555404784855. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band19 :
    markedGateSample 79 3481180969 3459032645 =
      ⟨157447580072094654169153536000, 86133819512589306084458496000, 71404707754996541907019392614400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 20: 409 through 433, 5 primes, reciprocal ticks 1186467348090. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band20 :
    markedGateSample 79 3461438793 3442496720 =
      ⟨157436518675450802380288819200, 86072000514721613306501529600, 67720192795227624021786466713600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 21: 439 through 467, 7 primes, reciprocal ticks 1545501172984. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band21 :
    markedGateSample 79 3446271821 3426215968 =
      ⟨157427787457838928404466892800, 86009422078374426695643955200, 64973035899861798789638730547200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 22: 479 through 509, 6 primes, reciprocal ticks 1215904764252. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band22 :
    markedGateSample 79 3427587188 3407667883 =
      ⟨157417473171203689535491276800, 85934926612541809272972902400, 61813764596208151095485556326400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 23: 521 through 557, 5 primes, reciprocal ticks 932070056980. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band23 :
    markedGateSample 79 3409577879 3388258617 =
      ⟨157407207249949390514788761600, 85856608378747345913354649600, 58794696995992060521901090406400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 24: 563 through 607, 9 primes, reciprocal ticks 1541516620363. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band24 :
    markedGateSample 79 3392965583 3369743960 =
      ⟨157397413681200616507087257600, 85775822218123731110146867200, 56088807730858486602205338009600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 25: 613 through 659, 9 primes, reciprocal ticks 1418440730121. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band25 :
    markedGateSample 79 3374734319 3352041022 =
      ⟨157387323651038254486624665600, 85696980410571791332854988800, 53329543078955537563885397606400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 26: 661 through 709, 7 primes, reciprocal ticks 1023908852336. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band26 :
    markedGateSample 79 3358580708 3336290000 =
      ⟨157378444616399053639031193600, 85621822757205616529296588800, 50979950472315180531207005798400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 27: 719 through 773, 10 primes, reciprocal ticks 1340830504279. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band27 :
    markedGateSample 79 3340558955 3317676276 =
      ⟨157368856434269647556719411200, 85529965187528246530356019200, 48479265075343149188943917875200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 28: 787 through 839, 9 primes, reciprocal ticks 1104849555308. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band28 :
    markedGateSample 79 3321196005 3300030000 =
      ⟨157359670135712630118560563200, 85443004656658808341423718400, 46116118599720631290326679552000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 29: 853 through 911, 10 primes, reciprocal ticks 1141055221793. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band29 :
    markedGateSample 79 3303940530 3282297459 =
      ⟨157351448348854125161073868800, 85347662247106492601991168000, 44027099107551594558102542745600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 30: 919 through 991, 11 primes, reciprocal ticks 1152576493717. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band30 :
    markedGateSample 79 3287971691 3264168741 =
      ⟨157343903002242236504486707200, 85250183941359662643648921600, 42170802046538110723046139494400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 31: 997 through 1069, 13 primes, reciprocal ticks 1257811427392. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band31 :
    markedGateSample 79 3270516227 3247850762 =
      ⟨157335996764886796041899212800, 85168104631842542122539417600, 40248363377028447648199213056000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 32: 1087 through 1171, 13 primes, reciprocal ticks 1160312386594. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band32 :
    markedGateSample 79 3251997668 3228222407 =
      ⟨157327815367615193138331648000, 85057648827422767370993664000, 38335025090522082700451590963200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 33: 1181 through 1259, 12 primes, reciprocal ticks 986126546750. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band33 :
    markedGateSample 79 3234226095 3212616189 =
      ⟨157320167314228132489828761600, 84972106405891292139985305600, 36576928179231504715449630720000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 34: 1277 through 1381, 16 primes, reciprocal ticks 1216368394125. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band34 :
    markedGateSample 79 3217480426 3192695853 =
      ⟨157313941809074153183143526400, 84863321527667914324574208000, 35135391643574731041888062668800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 35: 1399 through 1499, 18 primes, reciprocal ticks 1239334099634. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band35 :
    markedGateSample 79 3197929511 3175036937 =
      ⟨157305884684616669608725708800, 84767233852351352747379916800, 33461324200223676387426513715200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 36: 1511 through 1627, 19 primes, reciprocal ticks 1206170186228. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band36 :
    markedGateSample 79 3181427692 3157388949 =
      ⟨157299674976902616363800985600, 84669247222475099501179699200, 32129811398815541533979600486400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 37: 1637 through 1759, 16 primes, reciprocal ticks 939814175617. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band37 :
    markedGateSample 79 3164266001 3140587821 =
      ⟨157293482283752479751090995200, 84574725026993052603855667200, 30835097245128465214480790323200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 38: 1777 through 1913, 19 primes, reciprocal ticks 1030014009797. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band38 :
    markedGateSample 79 3146682703 3122511744 =
      ⟨157288027715484084568719360000, 84475689152166487564694323200, 29679811401983037449866680729600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 39: 1931 through 2087, 22 primes, reciprocal ticks 1094831574249. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band39 :
    markedGateSample 79 3128874378 3103762027 =
      ⟨157283206161049284248862720000, 84370411276052782812128870400, 28589604783308442616314042777600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 40: 2089 through 2251, 20 primes, reciprocal ticks 922599149710. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band40 :
    markedGateSample 79 3112022550 3087469342 =
      ⟨157279255126508825960251392000, 84280448604257836972218777600, 27685209417993472671745258291200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 41: 2267 through 2459, 29 primes, reciprocal ticks 1231091492408. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band41 :
    markedGateSample 79 3094501254 3068434192 =
      ⟨157275562488119518180147200000, 84177602874261546672114892800, 26840613864958916526085452595200⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 42: 2467 through 2671, 23 primes, reciprocal ticks 893691001213. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band42 :
    markedGateSample 79 3076385662 3050622827 =
      ⟨157271862040678173039132672000, 84082896402236497435557888000, 26009651347424619785439569510400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 43: 2677 through 2897, 32 primes, reciprocal ticks 1154622611753. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band43 :
    markedGateSample 79 3058881071 3033129227 =
      ⟨157268481488149361417256960000, 83988176503875887670755328000, 25254740343219042004667832729600⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 44: 2903 through 3137, 27 primes, reciprocal ticks 895759966940. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band44 :
    markedGateSample 79 3041514900 3015987032 =
      ⟨157265511493194346225729536000, 83909357402148078359150592000, 24590052812850327454878793728000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 45: 3163 through 3413, 34 primes, reciprocal ticks 1035744619803. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band45 :
    markedGateSample 79 3023135586 2997825339 =
      ⟨157262903725879803015069696000, 83825450564666398735859712000, 23936525756961527328124855910400⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 46: 3433 through 3709, 38 primes, reciprocal ticks 1064744893609. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band46 :
    markedGateSample 79 3005583932 2979912216 =
      ⟨157260549472630781015752704000, 83751452806341109464170496000, 23380928172432149805827673292800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 47: 3719 through 4027, 39 primes, reciprocal ticks 1006131078655. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band47 :
    markedGateSample 79 2988437949 2962195356 =
      ⟨157258620215962333940809728000, 83693528377817517728464896000, 22886315495468469490909446144000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 48: 4049 through 4373, 40 primes, reciprocal ticks 951404880519. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band48 :
    markedGateSample 79 2970221724 2944442267 =
      ⟨157256760555488296233861120000, 83623558573634733767393280000, 22433606393289131536932667392000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 49: 4391 through 4751, 43 primes, reciprocal ticks 941684320846. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band49 :
    markedGateSample 79 2952847168 2926586172 =
      ⟨157255396846273518077214720000, 83561996119015741631496192000, 22064038634834926803408125952000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 50: 4759 through 5153, 47 primes, reciprocal ticks 948568168812. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band50 :
    markedGateSample 79 2935602563 2909092322 =
      ⟨157254519056434120643051520000, 83507131746082432289341440000, 21731425718027986490401751040000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 51: 5167 through 5591, 51 primes, reciprocal ticks 947309163658. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band51 :
    markedGateSample 79 2917977817 2891521981 =
      ⟨157253641266594723208888320000, 83463237238170621167271936000, 21428248399297285088216088576000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 52: 5623 through 6079, 55 primes, reciprocal ticks 943106622193. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band52 :
    markedGateSample 79 2899856309 2873498710 =
      ⟨157253158482183054620098560000, 83411175522795959347052544000, 21196168497525137828197957632000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 53: 6089 through 6599, 60 primes, reciprocal ticks 947743843616. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band53 :
    markedGateSample 79 2882796413 2855820934 =
      ⟨157252675697771386031308800000, 83369893066649098018357248000, 20997488458332314583749885952000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 54: 6607 through 7159, 63 primes, reciprocal ticks 916336907573. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band54 :
    markedGateSample 79 2865302128 2838277926 =
      ⟨157252675697771386031308800000, 83336364002755085740277760000, 20835918469637185071652798464000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 55: 7177 through 7759, 69 primes, reciprocal ticks 922682533504. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band55 :
    markedGateSample 79 2847570871 2820943627 =
      ⟨157252675697771386031308800000, 83307215110159666658672640000, 20681319501747634542691221504000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 56: 7789 through 8447, 72 primes, reciprocal ticks 886869414392. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band56 :
    markedGateSample 79 2830036906 2802645568 =
      ⟨157252675697771386031308800000, 82743910361300197850480640000, 20574938556041522762829791232000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 57: 8461 through 9173, 80 primes, reciprocal ticks 907781263402. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band57 :
    markedGateSample 79 2812304983 2784886998 =
      ⟨157252675697771386031308800000, 81868693121355151552020480000, 20459058820765904074262446080000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 58: 9181 through 9949, 90 primes, reciprocal ticks 941390778756. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band58 :
    markedGateSample 79 2794805784 2767396656 =
      ⟨156795465580899882479124480000, 81071801744002491686584320000, 19415694883687418877098065920000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 59: 9967 through 10799, 88 primes, reciprocal ticks 847802103147. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band59 :
    markedGateSample 79 2777204861 2749739647 =
      ⟨156272939733046735562342400000, 80136648338600435200819200000, 18257713253699171157257748480000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 60: 10831 through 11743, 94 primes, reciprocal ticks 834538222945. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band60 :
    markedGateSample 79 2759391971 2731690157 =
      ⟨155723578011726563754639360000, 79306948842547131894988800000, 17167766576846366075246346240000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 61: 11777 through 12743, 112 primes, reciprocal ticks 914611866788. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band61 :
    markedGateSample 79 2741449806 2714088438 =
      ⟨155239532021388035311534080000, 78468352319478793167175680000, 16219464892536628696213094400000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 62: 12757 through 13841, 115 primes, reciprocal ticks 865184796474. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band62 :
    markedGateSample 79 2724322816 2696286779 =
      ⟨154754120311485080996413440000, 77626877899722715708784640000, 15316656351492669304020664320000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 63: 13859 through 15031, 121 primes, reciprocal ticks 837561517121. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band63 :
    markedGateSample 79 2706569506 2678522503 =
      ⟨154268162313756356332486656000, 76742065741610102072279040000, 14440157651610151587239952384000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 64: 15053 through 16319, 136 primes, reciprocal ticks 869236608223. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band64 :
    markedGateSample 79 2688861671 2660815129 =
      ⟨153775327563866577869733888000, 75857253583497488435773440000, 13612948787780339943176404992000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 65: 16333 through 17713, 141 primes, reciprocal ticks 828522856887. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band65 :
    markedGateSample 79 2671374999 2643160863 =
      ⟨153273323811095394341879808000, 74896600383260936487567360000, 12808165237856730895280504832000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 66: 17729 through 19237, 148 primes, reciprocal ticks 802792165429. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band66 :
    markedGateSample 79 2653801801 2625384280 =
      ⟨152766465941317774561247232000, 74062348919897615058862080000, 12016471536042593143140384768000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 67: 19249 through 20887, 167 primes, reciprocal ticks 833724996667. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band67 :
    markedGateSample 79 2636176476 2607660513 =
      ⟨152307052308332428306415616000, 73074671900053682792693760000, 11382618395478637558590603264000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 68: 20897 through 22679, 184 primes, reciprocal ticks 845762868780. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band68 :
    markedGateSample 79 2618574912 2589932228 =
      ⟨151771069736516191009112064000, 72211653144850246831964160000, 10649611687313515209950232576000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 69: 22691 through 24631, 196 primes, reciprocal ticks 829780466878. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band69 :
    markedGateSample 79 2600927009 2572149237 =
      ⟨151311014626395588931878912000, 71348634389646810871234560000, 10057094579215263184629792768000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 70: 24659 through 26737, 207 primes, reciprocal ticks 805129748536. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band70 :
    markedGateSample 79 2583105373 2554479075 =
      ⟨150850638777707358943444992000, 70402633061827659914280960000, 9480379020480243563923243008000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 71: 26759 through 29033, 223 primes, reciprocal ticks 799066807380. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band71 :
    markedGateSample 79 2565593284 2536735215 =
      ⟨150390262929019128955011072000, 69440035219485365958082560000, 8903663461745223943216693248000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 72: 29059 through 31517, 233 primes, reciprocal ticks 769505274951. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band72 :
    markedGateSample 79 2547925108 2519053981 =
      ⟨149895278287065762697838592000, 68456511337092152568053760000, 8375603220535184195214901248000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 73: 31531 through 34231, 265 primes, reciprocal ticks 806474094997. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band73 :
    markedGateSample 79 2530431441 2501262772 =
      ⟨149400293645112396440666112000, 67549716268218977102069760000, 7847542979325144447213109248000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 74: 34253 through 37159, 280 primes, reciprocal ticks 784875210270. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band74 :
    markedGateSample 79 2512689216 2483585767 =
      ⟨148980988495045923157573632000, 66642921199345801636085760000, 7415584810062780058596016128000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 75: 37171 through 40351, 296 primes, reciprocal ticks 764312063984. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band75 :
    markedGateSample 79 2495171595 2465836429 =
      ⟨148534411551224777599352832000, 65736126130472626170101760000, 7015994767784423942183190528000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 76: 40357 through 43801, 331 primes, reciprocal ticks 787136104208. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band76 :
    markedGateSample 79 2477550860 2448166718 =
      ⟨147998519218639402929487872000, 64742969626468672088309760000, 6536486717050396602487799808000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 77: 43853 through 47569, 340 primes, reciprocal ticks 744498405847. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band77 :
    markedGateSample 79 2459749645 2430392727 =
      ⟨147548165364002635332452352000, 63749813122464718006517760000, 6144809546873783474850889728000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 78: 47581 through 51647, 382 primes, reciprocal ticks 770340906502. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band78 :
    markedGateSample 79 2442267238 2412677710 =
      ⟨147175796165683230730616832000, 62756656618460763924725760000, 5856789001458070536824291328000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 79: 51659 through 56053, 402 primes, reciprocal ticks 746705526119. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band79 :
    markedGateSample 79 2424647588 2395045670 =
      ⟨146710334667783974978322432000, 61932336720137482036838400000, 5496763319688429364291043328000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 80: 56081 through 60887, 446 primes, reciprocal ticks 763893059171. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band80 :
    markedGateSample 79 2407048993 2377229169 =
      ⟨146244873169884719226028032000, 60889522390933330250956800000, 5136737637918788191757795328000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 81: 60889 through 66109, 468 primes, reciprocal ticks 737043111735. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band81 :
    markedGateSample 79 2389424082 2359506746 =
      ⟨145781649498653576279359488000, 59846708061729178465075200000, 4807548485340102205145874432000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 82: 66137 through 71777, 502 primes, reciprocal ticks 728090814182. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band82 :
    markedGateSample 79 2371709101 2341789926 =
      ⟨145411518127002284483149824000, 58989282946605764774461440000, 4550364469115344453040603136000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 83: 71789 through 77933, 553 primes, reciprocal ticks 739124047289. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band83 :
    markedGateSample 79 2354138303 2324067464 =
      ⟨144948853912438169737887744000, 57830600358601151679037440000, 4228884448834397262909014016000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 84: 77951 through 84589, 588 primes, reciprocal ticks 723843181434. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band84 :
    markedGateSample 79 2336493315 2306416215 =
      ⟨144478501094871256705007616000, 56903654288197461202698240000, 3923039062731261248677085184000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 85: 84629 through 91867, 631 primes, reciprocal ticks 715420218660. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band85 :
    markedGateSample 79 2318881021 2288639423 =
      ⟨144092992517214368333561856000, 55976708217793770726359040000, 3697124314862125848371134464000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 86: 91873 through 99733, 694 primes, reciprocal ticks 725180642787. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band86 :
    markedGateSample 79 2301282952 2270945101 =
      ⟨143707483939557479962116096000, 54957067540349711202385920000, 3471209566992990448065183744000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 87: 99761 through 108301, 735 primes, reciprocal ticks 706968879413. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band87 :
    markedGateSample 79 2283633469 2253194127 =
      ⟨143225598217486369497808896000, 53844732255865282630778880000, 3188816132156571197682745344000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 88: 108343 through 117577, 790 primes, reciprocal ticks 699821843922. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band88 :
    markedGateSample 79 2265950847 2235494568 =
      ⟨142916454847886088191606784000, 52732396971380854059171840000, 3035243495920232663535845376000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 89: 117617 through 127669, 862 primes, reciprocal ticks 703519149668. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band89 :
    markedGateSample 79 2248352505 2217758721 =
      ⟨142490922397513969764925440000, 51620061686896425487564800000, 2841055597382123295395020800000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 90: 127679 through 138617, 940 primes, reciprocal ticks 706332313575. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band90 :
    markedGateSample 79 2230763964 2200038765 =
      ⟨142065389947141851338244096000, 50765947093453024977223680000, 2646867698844013927254196224000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 91: 138629 through 150503, 995 primes, reciprocal ticks 688429344969. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band91 :
    markedGateSample 79 2213133367 2182319987 =
      ⟨141639857496769732911562752000, 49574159288648280079073280000, 2452679800305904559113371648000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 92: 150517 through 163417, 1076 primes, reciprocal ticks 686071539148. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band92 :
    markedGateSample 79 2195504326 2164589598 =
      ⟨141323750327776898627665920000, 48680318435044721405460480000, 2314479855727417127684014080000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 93: 163433 through 177427, 1149 primes, reciprocal ticks 674338073180. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band93 :
    markedGateSample 79 2177864067 2146873888 =
      ⟨140910386552549798345441280000, 47488530630239976507310080000, 2150055874489686138248232960000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 94: 177431 through 192637, 1268 primes, reciprocal ticks 685656420396. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band94 :
    markedGateSample 79 2160255608 2129159408 =
      ⟨140600363721129473133772800000, 46296742825435231609159680000, 2026737888561387896171397120000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

/- Band 95: 192667 through 209159, 1343 primes, reciprocal ticks 668795684550. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateCap79Band95 :
    markedGateSample 79 2142603688 2111436569 =
      ⟨140186999945902372851548160000, 45159127193576156933652480000, 1862313907323656906735616000000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

#print axioms pilotMarkedGateCap79Band0
#print axioms pilotMarkedGateCap79Band1
#print axioms pilotMarkedGateCap79Band2
#print axioms pilotMarkedGateCap79Band3
#print axioms pilotMarkedGateCap79Band4
#print axioms pilotMarkedGateCap79Band5
#print axioms pilotMarkedGateCap79Band6
#print axioms pilotMarkedGateCap79Band7
#print axioms pilotMarkedGateCap79Band8
#print axioms pilotMarkedGateCap79Band9
#print axioms pilotMarkedGateCap79Band10
#print axioms pilotMarkedGateCap79Band11
#print axioms pilotMarkedGateCap79Band12
#print axioms pilotMarkedGateCap79Band13
#print axioms pilotMarkedGateCap79Band14
#print axioms pilotMarkedGateCap79Band15
#print axioms pilotMarkedGateCap79Band16
#print axioms pilotMarkedGateCap79Band17
#print axioms pilotMarkedGateCap79Band18
#print axioms pilotMarkedGateCap79Band19
#print axioms pilotMarkedGateCap79Band20
#print axioms pilotMarkedGateCap79Band21
#print axioms pilotMarkedGateCap79Band22
#print axioms pilotMarkedGateCap79Band23
#print axioms pilotMarkedGateCap79Band24
#print axioms pilotMarkedGateCap79Band25
#print axioms pilotMarkedGateCap79Band26
#print axioms pilotMarkedGateCap79Band27
#print axioms pilotMarkedGateCap79Band28
#print axioms pilotMarkedGateCap79Band29
#print axioms pilotMarkedGateCap79Band30
#print axioms pilotMarkedGateCap79Band31
#print axioms pilotMarkedGateCap79Band32
#print axioms pilotMarkedGateCap79Band33
#print axioms pilotMarkedGateCap79Band34
#print axioms pilotMarkedGateCap79Band35
#print axioms pilotMarkedGateCap79Band36
#print axioms pilotMarkedGateCap79Band37
#print axioms pilotMarkedGateCap79Band38
#print axioms pilotMarkedGateCap79Band39
#print axioms pilotMarkedGateCap79Band40
#print axioms pilotMarkedGateCap79Band41
#print axioms pilotMarkedGateCap79Band42
#print axioms pilotMarkedGateCap79Band43
#print axioms pilotMarkedGateCap79Band44
#print axioms pilotMarkedGateCap79Band45
#print axioms pilotMarkedGateCap79Band46
#print axioms pilotMarkedGateCap79Band47
#print axioms pilotMarkedGateCap79Band48
#print axioms pilotMarkedGateCap79Band49
#print axioms pilotMarkedGateCap79Band50
#print axioms pilotMarkedGateCap79Band51
#print axioms pilotMarkedGateCap79Band52
#print axioms pilotMarkedGateCap79Band53
#print axioms pilotMarkedGateCap79Band54
#print axioms pilotMarkedGateCap79Band55
#print axioms pilotMarkedGateCap79Band56
#print axioms pilotMarkedGateCap79Band57
#print axioms pilotMarkedGateCap79Band58
#print axioms pilotMarkedGateCap79Band59
#print axioms pilotMarkedGateCap79Band60
#print axioms pilotMarkedGateCap79Band61
#print axioms pilotMarkedGateCap79Band62
#print axioms pilotMarkedGateCap79Band63
#print axioms pilotMarkedGateCap79Band64
#print axioms pilotMarkedGateCap79Band65
#print axioms pilotMarkedGateCap79Band66
#print axioms pilotMarkedGateCap79Band67
#print axioms pilotMarkedGateCap79Band68
#print axioms pilotMarkedGateCap79Band69
#print axioms pilotMarkedGateCap79Band70
#print axioms pilotMarkedGateCap79Band71
#print axioms pilotMarkedGateCap79Band72
#print axioms pilotMarkedGateCap79Band73
#print axioms pilotMarkedGateCap79Band74
#print axioms pilotMarkedGateCap79Band75
#print axioms pilotMarkedGateCap79Band76
#print axioms pilotMarkedGateCap79Band77
#print axioms pilotMarkedGateCap79Band78
#print axioms pilotMarkedGateCap79Band79
#print axioms pilotMarkedGateCap79Band80
#print axioms pilotMarkedGateCap79Band81
#print axioms pilotMarkedGateCap79Band82
#print axioms pilotMarkedGateCap79Band83
#print axioms pilotMarkedGateCap79Band84
#print axioms pilotMarkedGateCap79Band85
#print axioms pilotMarkedGateCap79Band86
#print axioms pilotMarkedGateCap79Band87
#print axioms pilotMarkedGateCap79Band88
#print axioms pilotMarkedGateCap79Band89
#print axioms pilotMarkedGateCap79Band90
#print axioms pilotMarkedGateCap79Band91
#print axioms pilotMarkedGateCap79Band92
#print axioms pilotMarkedGateCap79Band93
#print axioms pilotMarkedGateCap79Band94
#print axioms pilotMarkedGateCap79Band95

end UnifiedSievePilot

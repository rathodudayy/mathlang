(function () {
  'use strict';

  const header = document.getElementById('site-header');
  const headerInner = header.querySelector('.header-inner');
  const siteMenu = document.getElementById('site-menu');
  const statusBadge = document.getElementById('wasm-status');
  const themeToggle = document.getElementById('theme-toggle');
  const colorMeta = document.querySelector('meta[name="color-scheme"]');

  const views = {
    verifier: { el: document.getElementById('view-verifier'), h1: document.getElementById('verifier-h1'), title: 'MathLang | Browser WASM Verifier & Playground' },
    visuals: { el: document.getElementById('view-visuals'), h1: document.getElementById('visuals-h1'), title: 'Visual Proofs | MathLang' },
    audit: { el: document.getElementById('view-audit'), h1: document.getElementById('audit-h1'), title: 'Audit & Proof Spines | MathLang' },
    playground: { el: document.getElementById('view-playground'), h1: document.getElementById('playground-h1'), title: 'Playground | MathLang' },
    guide: { el: document.getElementById('view-guide'), h1: document.getElementById('guide-h1'), title: 'Guide | MathLang' },
  };

  /* ==================== RESPONSIVE NAVBAR ==================== */
  let lastWideWidth = 0;
  function syncNavLayout() {
    const curW = header.clientWidth;
    const isWide = header.classList.contains('is-wide');
    if (!isWide && curW <= lastWideWidth && lastWideWidth > 0) return;

    const wasOpen = !isWide && siteMenu.matches(':popover-open');
    header.classList.add('is-measuring');
    header.classList.add('is-wide');
    siteMenu.removeAttribute('popover');
    const fits = headerInner.scrollWidth <= headerInner.clientWidth + 1;
    if (fits) {
      lastWideWidth = 0;
    } else {
      header.classList.remove('is-wide');
      siteMenu.setAttribute('popover', 'auto');
      lastWideWidth = curW;
      if (wasOpen && typeof siteMenu.showPopover === 'function') {
        try { siteMenu.showPopover(); } catch {}
      }
    }
    requestAnimationFrame(() => header.classList.remove('is-measuring'));
  }
  const ro = new ResizeObserver(() => syncNavLayout());
  ro.observe(header);
  ro.observe(siteMenu);
  syncNavLayout();

  /* ==================== DARK MODE TOGGLE (SYSTEM-AWARE 2-STATE) ==================== */
  function systemIsDark() {
    return window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches;
  }
  function currentRenderedScheme() {
    const c = colorMeta.content;
    if (c === 'light' || c === 'dark') return c;
    return systemIsDark() ? 'dark' : 'light';
  }
  themeToggle.addEventListener('click', () => {
    const target = currentRenderedScheme() === 'dark' ? 'light' : 'dark';
    const sys = systemIsDark() ? 'dark' : 'light';
    try {
      if (target === sys) {
        localStorage.removeItem('color-scheme');
        colorMeta.content = 'light dark';
      } else {
        localStorage.setItem('color-scheme', target);
        colorMeta.content = target;
      }
    } catch {
      colorMeta.content = target === sys ? 'light dark' : target;
    }
  });
  window.addEventListener('storage', (e) => {
    if (e.key === 'color-scheme') {
      colorMeta.content = (e.newValue === 'light' || e.newValue === 'dark') ? e.newValue : 'light dark';
    }
  });

  /* ==================== HASH VIEW ROUTER ==================== */
  function showView(name, moveFocus) {
    const key = Object.prototype.hasOwnProperty.call(views, name) ? name : 'verifier';
    for (const [k, v] of Object.entries(views)) v.el.hidden = (k !== key);
    document.title = views[key].title;
    document.querySelectorAll('.site-menu a[data-nav]').forEach((a) => {
      if (a.getAttribute('data-nav') === key) a.setAttribute('aria-current', 'page');
      else a.removeAttribute('aria-current');
    });
    if (siteMenu.matches(':popover-open') && typeof siteMenu.hidePopover === 'function') {
      try { siteMenu.hidePopover(); } catch {}
    }
    if (moveFocus) {
      window.scrollTo({ top: 0, behavior: 'auto' });
      views[key].h1.focus();
    }
  }
  document.querySelectorAll('a[data-nav]').forEach((a) => {
    a.addEventListener('click', (e) => {
      const target = a.getAttribute('data-nav');
      if (!target) return;
      e.preventDefault();
      if (location.hash !== '#' + target) location.hash = '#' + target;
      showView(target, true);
    });
  });
  window.addEventListener('hashchange', () => {
    const h = (location.hash || '#verifier').slice(1);
    showView(h, false);
  });

  /* ==================== VERIFIER UI ==================== */
  const btnVerifyAll = document.getElementById('btn-verify-all');
  const batchSummary = document.getElementById('batch-summary');
  const filterWrap = document.getElementById('domain-filters');
  const galleryGrid = document.getElementById('gallery-grid');
  const activeReceipt = document.getElementById('active-receipt');
  const lbBody = document.getElementById('leaderboard-body');
  const dropzone = document.getElementById('dropzone');
  const fileInput = document.getElementById('file-input');
  const dropLabel = document.getElementById('drop-label');
  const dropResult = document.getElementById('drop-result');

  const certTabs = [
    { tab: document.getElementById('cert-tab-file'), panel: document.getElementById('cert-panel-file') },
    { tab: document.getElementById('cert-tab-paste'), panel: document.getElementById('cert-panel-paste') },
  ];
  const pasteMspb = document.getElementById('paste-mspb');
  const pasteMpb = document.getElementById('paste-mpb');
  const btnVerifyPaste = document.getElementById('btn-verify-paste');
  const btnLoadSamplePaste = document.getElementById('btn-load-sample-paste');
  const btnClearPaste = document.getElementById('btn-clear-paste');

  function selectCertTab(idx) {
    certTabs.forEach((p, i) => {
      p.tab.setAttribute('aria-selected', i === idx ? 'true' : 'false');
      p.panel.hidden = i !== idx;
    });
  }
  certTabs.forEach((p, i) => {
    p.tab.addEventListener('click', () => selectCertTab(i));
    p.tab.addEventListener('keydown', (e) => {
      if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
        const n = (i + 1) % certTabs.length;
        selectCertTab(n);
        certTabs[n].tab.focus();
      }
    });
  });

  let indexData = null;
  let activeDomain = 'All';
  const verifiedState = new Map();

  function mk(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = String(text);
    return el;
  }

  function decodeBytes(raw) {
    const s = String(raw || '').trim().replace(/\s+/g, '');
    if (!s) throw new Error('Input is empty');
    if (/^[0-9a-fA-F]+$/.test(s) && s.length % 2 === 0) {
      const out = new Uint8Array(s.length / 2);
      for (let i = 0; i < out.length; i++) out[i] = parseInt(s.slice(i * 2, i * 2 + 2), 16);
      return out;
    }
    const bin = atob(s);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function bytesToBase64(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
    return btoa(s);
  }

  const CONSTITUTION_ROOTS = {
    PEANO: new Set([
      '6b0e8ac4b85c79902d9e1887c836ec194a416b762f768715d60af508f4cb4f8c',
      'e3a60f09dbcface2bcdcc0f32e55ca6680c1641241d1697661abed44b51fd6db',
      '9bc1777ef8d485285d014405fe7fc26df3a3857e48695173bc4835756b47b84e',
      'b60aa27417364c03ce08152f0bdb2db9c6accf1b66515222239e225470404325',
      'cbc0582ee124923ab3bec63e43cce32bf30dd67bcb0b83f1cadbdbb0c69e8887',
      '748dc693820c7f3166eaa370a650038c648a44629b8f46cd60cc41e78846b1d6',
      '03de9ed66371e0ae0d68f9dd9613877312b3389248878821d4159cf41ad5fc9b',
      'fe361a27e4c1266f63c7b7f463f6e004b39ebda195f2414893c6fb6b6cbfa8e6',
      'b794784c6002d4c508e7c620c6f99d65d05f32f0fc1c84de96800e3d6f6f2728',
      'acd8f2236f022f00cf1bf846081fafaf1661c3d1cc7ef40665160c49fc4418c8',
      '77c6753449322471b2e4f02282661b34461fde742d6c315ec9385a4d50f02119',
      'ba99658d877df6a31ca2868131988a20078f3c0d89b89f81a309863fa538d45f',
      '1f780801f69d2b8a0de8914012e283a2f00ab02a6c0ec553202bf529cbd9dea9',
      'a84090137a42150481a3a4c8ee3734e93d3def703fadc1c9663698c9568a7445',
      'cbe36d551092846d27cfbf2d50ff80963a08bbf0f13d0260fceb0bcc1e3f7613',
      '9e39347d4d9f144311a70b9ff81ab5531c4247625a245d515e9365ce3a4038dc',
      '6bdaf2d212b99724edeaed9a068ee3415871aa2756f67d0ad2dd77c22b91f0b6',
      '265938fb638494ff14c43c56ae3e903b7318c1254d736fe9f60778149b492327',
      '8b49858f045a641804cd62c4fda55f8dc09a922d2e42e22220a2a1bdaac131f2',
      'fc0613006e066eb49d89e343140b1b1b916a88e57ba3c22ced2b98e7d06c64a1',
      '28748c314b57677cc7d9b644cd6d685de7b84ce583561e50086c36daee3ca930',
      '46c3cf8cd9e3fb646d23be64634160c7697246c91301b6856d1150e281b6d017',
      '1c1249269c4cc3210a8eef4a9a635e72b1a25fba503f12c24eb82b4bc66c10a1',
      'cf0fc6da8eb1aee9c9f49cd4937b5c56a6797c6514dbd82d589bfbe4f390ee53',
      '13f38866348f81e179157a0ee3b6b1c882bef7276fe03db420d8f913cfd2dc66',
      'df20d5dde228a977f9d37ade0dfceac69a6b72b2df84ced7608ba46d94227001',
      '1b47ed6db287fa4bfff064dfe1563da0dc20fac26a9717650622a5eff837f5d5',
      '772ff71b791227ffe702e625eac06860159cf40592051c9bd61e623115d0a3fb',
      '7102c8df78aafee9caabcb93562ccb779e9f61d3f72f109db161264efd08e9ef',
      'cc4370b169829e7d43f64b571a348d57526ada7b6b856cf9414f0e98d7029e9f',
      'c2498cb0d4f16ad7382e51de6c5f4d1ffe7694ecbe82db819b52026ec1ae87b3',
      'b057c7c2c8696ebf490bd6834a37d46ce181c1b78d677a887d562309679ecd74',
    ]),
    ZFC: new Set([
      '001eb585653e3f7ebd0c59cd1d12df5d6fa7bc30c2c6786826bc57d085f21774',
      '041976eb8bd53d036e796523cfee1aab87db814e9fcc3b297a2d00ff164d718c',
      '091760648b3f1cee938fc79519b21b8ed4618969f2210b71f7257d356d59ff31',
      '09476bf061f86dbd5fcae7994c5503bf5edddee09bde4c3222ba0305ba2ee8a3',
      '0e260332c73753793fff51942dbf2577b126ade34811f4a2e0d5c13b02149f56',
      '11f9aa3814ee23a4b4e8706ddb783d2278cfee23a583e8b4c3c3c1da00f29f10',
      '161e30d6508ab7f350e63a3a968cb08a45ad4ce2786e2a3b7679f91e679e3f5b',
      '18a652cdcea9a53e46736e98635657f20857726e8d84acd5466d0ee2ff021877',
      '1e8cb4b0ada6926da97ee6f8978edfbb31184943d90fbc96de892d5de0a1024a',
      '246bcdf5475103588902c43e3569648a9db73c1e71d4c0c599af208007bb2ca7',
      '2591d017d5e109011fcc0b529959a67091b48712ac1075e92e2f3fe8b8f2f879',
      '277795d99e6897f3a571ba4c0ac7fdd6818f61de616eedd6bc3eb9b5478eff15',
      '28f3e508efe2f789c8f8a18b737534ed69971ccc61cb84bd221ef778f5e870b9',
      '314fa58e3ececda2b973697bc25884e22dca438311c466cdd85583d7a04594ba',
      '332fc607a1d091342da42fffd4268cfc1b39508c47b1cbc938dbc28926c61beb',
      '3363aff479e3871bc1bc0fa41fbdcb9c84cf7048999ad396240c8cd1e373b943',
      '388a27fbc8b5a0f3cf8f19c371e8018e1fa81372c4d96b550829bc2e4ae712e1',
      '388be3f5535ae1afaf05914bca7ee7e4f2316311bb1581c3480de4ba03f22252',
      '3d9a2937b0396da265e43c08580ab44009f75a678ca975abea287e7ceb77b20b',
      '462f0d4888a5ea96f3b6a8aa6c894a6e54af1d97fb792948f551d193aa57811c',
      '4866149a7caf20850e9afd8e72ff449fb71cf50673f0bb5336993431e847ca79',
      '491ce60598f764a925c456a1677b0f569ff302d834d803d9905715eac559d067',
      '498fbc8e17028ad84e72a7164e91730dce94d867f7a4991087acf2f03b3faac5',
      '49c6c47d3d250cde642d67c9681d6db3a30401efe9096a9c5f66a1ab5b45d20f',
      '4a8dcdafd682022ff4eb074a728c593f1d82a0b5ecf7e1882df815bff5e550bf',
      '4ec5290584109a5e21a978b64fbd6e3e9c253817806633c9b2915ccd2d23384f',
      '51079ae80431baf6950016695e212f293863e82695bc952487bc3dd45d32983f',
      '526ea7bfae21f77c3feb4acaa35b29ea3c5eed581568765cc7acaed06c6c4d16',
      '565b041d5fca10085120a8a237a5bfb03baf7978264cb6fc5045d2b2e7ae35c2',
      '64d88ed9fbb5fe2d1b41d3cf7117e1e09ae773db0753f032b513de0811034f41',
      '6691fa4a9d8020862534946d94fdebb5aab50b0ed2930777cd07f1bcba3257ee',
      '6824440b10b8fc3737a869886d05497bf6ebfea1cb9a9562d11502dc37b19fdf',
      '75523c03b51ee29863dcfb2eab186e99672afd4bca1b02f35d807f963a364969',
      '7872440d73d00c9c84781bbaf101fe69acff5f0e158a45189e2901df51a0bad4',
      '7c149ebdc01b712d6e36fdcdd39a84f593f45d708106513f91f457f1789804a8',
      '7c62ed693e1735021ac526f7e623edef57858dde251f4aa21b611308b3221d3a',
      '7c9b8628ef7f81ec11b6077e4ad8b4430ad0e6bbfcc8591672702b9278dc2213',
      '7f9a3293e2459ad7c39f29f77d7e4f9424ed1c57b5cdd5d5f96fb7f1b8c6d856',
      '82dd758e8c5fea5ce8acdf0e6af729a3b085f35b8d5b99d5bf4ef13032b58be3',
      '86d79d29f11fe559332e18cac38aeba045159005d7d5168a9fb2f354b0f990c3',
      '89b4b48df3472c9a5fe5ca71e4c1951da0dd6f29d61651f31a42c173a11a2b6f',
      '89de0bba859cc72ad1425875649e819a4708169cb5dfec40c3afb5f010d587f9',
      '8b2188d079f94c1dede7192665d2ebb2682a91bd531fdac907af708e2efa077c',
      '941c92df3f3193f72c1a222dc64bc8d2ad3301bcb58bc5f9aa9ae552fc23269e',
      '96cd8fd09bf3abd4dfe3ed6450a88839faa8f887637b06acdf435a1284e7e00f',
      '9d3d025729a2eb36aa07e1d3388b699d8d5d07f3c8ce630c712d6de5239f091c',
      'a0f12af7318ab3602803433399e33e6070ff347290a54191bf0d548ef1ee4151',
      'a120c0cd128b3c9b0c5c498bd68677d94400dd4de5b86dbb72b82651be4cf1fd',
      'a1547779ca6def1f563ef9269e0f092dcedb17d068467e60b350949b69a846b6',
      'a294a1678d02bf5985add1529d192ba6a396049a7ec0df37a37fe0c20459b4b3',
      'a3d203420352bc749266e09a525a45b4858a81e3aaec98bc71a28173162a8d2f',
      'aa1e4ea64599ce7b09de30b4d9f1f7e7ce7070b49b97051c89a399abf08185b6',
      'aa6363d083183f86ed7111a3aea4400076552ba72d226483839d8eee97c7d6e5',
      'af7b0ae98ac66ff1a7ed283e04e6c78239c48419fea4dec67dfcc596d7390efa',
      'b026b373c82a0c2a3e63ecd90d810679b76d0e917684318fb4ef95ff32d98f33',
      'b5dfc4fffab9b24840260a0204a1271350942e5f73db62c3f62eeec1211e45f5',
      'ba298a9bb6b43baee06829de188c542be017a19b236abbc8dab27efd507a8e1e',
      'be2ff5ff06767be20446d993ff60e08c167112263f1d635d84e987225b45aa0d',
      'c29350d5922d9a1a0742e629152ce996b8bdc512696c6cad651a78770d440bd1',
      'ccacdffbd17fafd5f66e83f450a23a99ff186061c1a36a1b58aeeb52adf4f392',
      'cfbf8f0345c52de5413ec19866daf234916226fced0c48158a9f0fadb04599cb',
      'd37ed007a381728f8045b7f37bf01f5c91ab28774a2b34252ce4f90fb865b869',
      'd5e26c379b33e34c5f2509f9c83d0b086958cc4b1643a8450a52e1c15f487e88',
      'd9cec07d07a31652a12968152e03220153f5c4822cd203b47d65e7a118ee1342',
      'dae93698ee2c29293a6dbc9acf1d6e9bb901d27667e1bb688ec81053e28823fc',
      'db5f425b7f83436e9306c91db738946aaec43fd62e2f364d20695449bdeab75b',
      'dbbfbe3376d8d5db60a21458ccd7e54f5e2c020ff1403331127c0c4186a24400',
      'e0845fc13d8c5eea738ad7d0e85ef6a67e76f5b52e03a9a1986ba34808cbebab',
      'e084ecfe271000514a3f8e6fee5be9e19e765e06edc89eb2c8b86cd88b7dbb4a',
      'e0bc222b60aec117414f6ce67be697773c287dfe91f3e576d0595dcb5454a214',
      'e11d9b8a79e4dad20ebd391aba56c1a83d486a64bdeabec7110e425ded526c4b',
      'ecb6ccfe64200606a68ea6dae9a77d276303e377cd0e3fb4b89179cef3e71953',
      'ef106023d27795d4f3bb7ce2e0b79efa6ddef76adb2eafd67fbe1397dda16c58',
      'f79e7e8ee2cabbf57347a5bba9292f92010283894d0cbc47796165a08f61760f',
      'f97564663090afa76ec06544cae47fcb7fa28ecc10db34c435b48b7ce83ea5f3',
      'f9e080a0878b3c14fac4544318e8f0f8db77fd7e88046178bf81ae75f7d7f4cd',
      'fb12bf96cbd9287c198fc694f1d383266653f9ffc710923a0a9b2c24cd2edd85',
    ]),
    RING: new Set([
      '84c5e56c2ccf6237ca98862b2a826c15ffe3e8d779db1628150c4eaf4fbe3661',
      'dbb544d49fe9b3b6d64b5fec1b8b088015262c08ade606e9c01662fcdd113127',
      '3d35e3b782ea5f640d974d115d0a4d1a7bd04ddd0b56dd509fc0810360760bce',
      '100bafe7d84ad502c33b32c1b2c95a8fae293556d6270580ac872437fb305de5',
      '17d75bfff6fdec50809b30c077f32e741d03197af903cde28be3b5966a06e251',
      '2c8b97b19c49da51eb4e192c1431275eb09a874b2056ddd650b7477a349f274e',
      '984aa994999908b5883166d3014d1e5796c4e2baa41be32791db909d95108584',
      '8ab4fdd975675f9a63ec8814cde324d3455656cc1dca17159c6100505c197cf7',
      'ea49256148dc31cda94c03f6e82f3714e1c1d99d45f3071f55bf7544aa4a0cb0',
      'fc9c8f6539053be3a6c1a6da1d3631c098ecd29c32e8ee8127064e28ce495002',
      '7b58180f64d3658f4341c2e975c7da8b5227b9cbefc9550762fcbc6ee1b21483',
      'b43a707f4a43f2d5cff0f8c36c885889879ebd13e8f5007a3c1a6b5100858f99',
      'aa5b8dd43411f9b952cfda23e7cd65048aa354af21c05e8d3e9df142b557aca0',
      'ba40a16209efd2b5b50ab02c902a0cc1cdf41fa25b6473495b9b9a3d89ac67c1',
      '9acb6094b1fb879d7596e392cf98415cb501bdd735b42bada5c431280404ea5c',
      '6ce4ab3670063a0e99e976c0bf39fa5a7f2ed53b9ff8a2e000f3d912e8fde4f6',
      '51a8025ef806477026d898075aca720290271732516a66cfee4d3b4330f253ce',
      '8fa3bec67403b12b14e99ba2f477e5e0b6ab15868cb77ee32dc33254e4a747bd',
      '846e9a44228ed4ec8abc6ef1de5e5a6c5e5558f961e026c7a58feb6772e69894',
      '64e1df2bb63ebedca4655688b81b1a0ece8047c3ffe81d51acb44fd45b1a04c4',
      '2fc2c1b92c6a580723f508aec948375da679052001cee79f6f6bbb27e81fabf5',
      '82bf6b17d5d82e683c1815641fde637060d3c56f3b12971669ab30c8d32e3fb8',
      '193cbbc3a589aaeb72343150ad4f8966bd038f9520422887057b6cbe7f8d9257',
      'd0469a19612064c3bbb40da07f9ab580a13adf37b449d73261c96cd855067a84',
      '38c61d586f55e30dab4a9f33818141b6de7d86de4311febc1567c3c6c03ba798',
      '9ab363e086a1cef01fb33843eaf80cbbfe224f163863c6150813dc30a0c37888',
      '82608a37c78d76891ba3e75ecd44f52eb10e45ebc885c0447a5d0b564a7e6961',
    ]),
  };

  function classifyTrust(liveAxioms, entry) {
    const merged = new Set(liveAxioms || []);
    if (entry && Array.isArray(entry.transitive_axiom_hashes)) {
      for (const h of entry.transitive_axiom_hashes) merged.add(h);
    }
    const list = Array.from(merged);
    const allPeano = list.every(h => CONSTITUTION_ROOTS.PEANO.has(h));
    if (allPeano) return { label: 'CANONICAL PEANO', cls: 'badge-trust-peano', unknown: [] };
    const allZfc = list.every(h => CONSTITUTION_ROOTS.ZFC.has(h));
    if (allZfc) return { label: 'CANONICAL ZFC', cls: 'badge-trust-zfc', unknown: [] };
    const allRing = list.length > 0 && list.every(h => CONSTITUTION_ROOTS.PEANO.has(h) || CONSTITUTION_ROOTS.RING.has(h));
    if (allRing) return { label: 'PARAMETRIC RING', cls: 'badge-trust-ring', unknown: [] };
    const unknown = list.filter(h => !CONSTITUTION_ROOTS.PEANO.has(h) && !CONSTITUTION_ROOTS.ZFC.has(h) && !CONSTITUTION_ROOTS.RING.has(h));
    return { label: 'CUSTOM AXIOMS (+' + unknown.length + ')', cls: 'badge-trust-custom', unknown };
  }

  const DOMAIN_INFO = {
    'Canonical Binary Peano': 'Arbitrary-scale arithmetic in Canonical Peano with zero new axioms using derived binary numerals.',
    'Jacobian 2026': 'Polynomial determinant collapse and 3-to-1 collision verification for the 2026 Alpoge-Fable counterexample.',
    'Brocard-Ramanujan 2026': 'Finite solutions (n = 4, 5, 7) and modular exclusions for n! + 1 = m^2.',
    'zf_157 Core': 'Core Cantor pairing and tag-separation arithmetization lemmas.',
    'GPS': 'Discrete geometric prime-spacing identities (gnomons and pronic midpoints).',
    'Number Theory': 'Fundamental divisibility and pronic number identities in Peano arithmetic.',
    'Ring Identities': 'Classic polynomial identities over any commutative ring.',
    'Ordered Ring & Field': 'Certified inequalities, exact Farkas linear arithmetic, SOS squares, and cleared-denominator rational proofs (linarith;, ordered_ring;, field_simp;).',
    'Peano': 'Core addition and multiplication laws proved from Peano induction.',
    'Core': 'Minimal Hilbert-style propositional logic theorems.',
    'Countermodels': 'Finite magma witness tables proving algebraic axioms are independent.',
    'Notebooks': 'Formal proof cells extracted from interactive MathLang notebooks.',
    'Metamath set.mm': 'Classical logic, predicate calculus, and ZFC theorems imported from Metamath.',
  };

  const proofDialog = document.getElementById('proof-dialog');
  const proofDialogTitle = document.getElementById('proof-dialog-title');
  const proofDialogClose = document.getElementById('proof-dialog-close');
  if (proofDialog) {
    if (proofDialogClose) proofDialogClose.addEventListener('click', () => proofDialog.close());
    if (!('closedBy' in HTMLDialogElement.prototype)) {
      proofDialog.addEventListener('click', (event) => {
        if (event.target !== proofDialog) return;
        const rect = proofDialog.getBoundingClientRect();
        const inside = rect.top <= event.clientY && event.clientY <= rect.top + rect.height &&
                       rect.left <= event.clientX && event.clientX <= rect.left + rect.width;
        if (!inside) proofDialog.close();
      });
    }
  }

  window.MathLangTrust = { classify: classifyTrust };

  function resolveReviewFromLock(r, spineObj, lockObj, entry) {
    if (entry && entry.kind === 'empirical') {
      return { state: 'EMPIRICAL', label: 'EMPIRICAL (NOT A PROOF)', cls: 'badge-warn', demoted_from: '', mismatch_fields: [], reviewer: '', note: '' };
    }
    const base = {
      state: 'MACHINE_PROVED_UNREAD',
      label: 'MACHINE-PROVED (UNREAD)',
      cls: 'badge-neutral',
      demoted_from: '',
      mismatch_fields: [],
      reviewer: '',
      reviewed_at: '',
      note: '',
    };
    const thmName = (spineObj && spineObj.theorem_name) || (entry && entry.name) || '';
    if (lockObj && lockObj.entries && typeof lockObj.entries === 'object') {
      const re = lockObj.entries[r.theorem_hash];
      if (re && re.state === 'HUMAN_REVIEWED') {
        const mm = [];
        if (re.spec_hash !== r.spec_hash) mm.push('spec_hash');
        if (re.theorem_hash !== r.theorem_hash) mm.push('theorem_hash');
        if (re.proof_hash !== r.proof_hash) mm.push('proof_hash');
        if (mm.length === 0) {
          return {
            state: 'HUMAN_REVIEWED',
            label: 'HUMAN-REVIEWED',
            cls: 'badge-accept',
            demoted_from: '',
            mismatch_fields: [],
            reviewer: re.reviewer || '',
            reviewed_at: re.reviewed_at || '',
            note: re.note || '',
          };
        }
        return { ...base, label: 'MACHINE-PROVED (DEMOTED)', cls: 'badge-warn', demoted_from: 'HUMAN_REVIEWED', mismatch_fields: mm, reviewer: re.reviewer || '' };
      }
      if (thmName) {
        for (const k of Object.keys(lockObj.entries)) {
          const e2 = lockObj.entries[k];
          if (e2 && e2.state === 'HUMAN_REVIEWED' && e2.theorem_name === thmName) {
            return { ...base, label: 'MACHINE-PROVED (DEMOTED)', cls: 'badge-warn', demoted_from: 'HUMAN_REVIEWED', mismatch_fields: ['theorem_hash'], reviewer: e2.reviewer || '' };
          }
        }
      }
      return base;
    }
    if (spineObj && spineObj.review_state === 'HUMAN_REVIEWED') {
      if (spineObj.spec_hash === r.spec_hash && spineObj.theorem_hash === r.theorem_hash && spineObj.proof_hash === r.proof_hash) {
        return {
          state: 'HUMAN_REVIEWED',
          label: 'HUMAN-REVIEWED',
          cls: 'badge-accept',
          demoted_from: '',
          mismatch_fields: [],
          reviewer: spineObj.reviewer || '',
          reviewed_at: spineObj.reviewed_at || '',
          note: spineObj.review_note || '',
        };
      }
    }
    if (spineObj && spineObj.demoted_from === 'HUMAN_REVIEWED') {
      return { ...base, label: 'MACHINE-PROVED (DEMOTED)', cls: 'badge-warn', demoted_from: 'HUMAN_REVIEWED', mismatch_fields: spineObj.mismatch_fields || [] };
    }
    return base;
  }

  function buildSpineNodeEl(node, totalOpBytes) {
    const hasBody = Boolean(node.idea || node.statement || (Array.isArray(node.children) && node.children.length > 0));
    const byteTxt = node.byte_size.toLocaleString() + ' B' +
      (totalOpBytes > 0 ? ' (' + Math.round((node.byte_size / totalOpBytes) * 100) + '%)' : '');
    if (!hasBody) {
      const leaf = mk('div', 'spine-node spine-node-leaf', '');
      leaf.appendChild(mk('span', 'spine-node-kind', node.kind || 'tactic'));
      leaf.appendChild(mk('span', 'spine-node-name', node.name || node.tactic || 'step'));
      leaf.appendChild(mk('span', 'spine-node-bytes mono', byteTxt));
      return leaf;
    }
    const det = mk('details', 'spine-node', '');
    if (node.kind === 'step' || node.kind === 'have' || node.kind === 'calc') det.open = true;
    const sum = mk('summary', 'spine-node-summary', '');
    sum.appendChild(mk('span', 'spine-node-kind', node.kind || 'step'));
    sum.appendChild(mk('span', 'spine-node-name', node.name || node.tactic || 'step'));
    if (node.tactic && node.name) sum.appendChild(mk('span', 'muted small mono', '[' + node.tactic + ']'));
    sum.appendChild(mk('span', 'spine-node-bytes mono', byteTxt));
    det.appendChild(sum);

    const body = mk('div', 'spine-node-body', '');
    if (node.idea) body.appendChild(mk('div', 'spine-node-idea', node.idea));
    if (node.statement) body.appendChild(mk('div', 'spine-stmt-box', node.statement));
    if (node.line > 0) body.appendChild(mk('div', 'muted small mono', 'line ' + node.line + ' | raw ' + (node.raw_bytes || 0).toLocaleString() + ' B | ops ' + (node.op_count || 0).toLocaleString()));
    if (Array.isArray(node.children) && node.children.length > 0) {
      const chWrap = mk('div', 'spine-node-children', '');
      for (const ch of node.children) chWrap.appendChild(buildSpineNodeEl(ch, totalOpBytes));
      body.appendChild(chWrap);
    }
    det.appendChild(body);
    return det;
  }

  function buildSpinePanel(spineObj, r, trust, rev) {
    const wrap = mk('div', 'spine-wrap', '');
    if (!spineObj) {
      wrap.appendChild(mk('p', 'muted small',
        'No compiled Proof Spine (.spine.json) attached to this certificate. Generate one locally with "math spine <file.math> --spec <file.mspec> -o proof.spine.json" and drop it alongside .mspb + .mpb.'));
      return wrap;
    }

    const hashMatch = spineObj.spec_hash === r.spec_hash &&
                      spineObj.theorem_hash === r.theorem_hash &&
                      spineObj.proof_hash === r.proof_hash;
    if (!hashMatch) {
      wrap.appendChild(mk('div', 'spine-alert',
        'WARNING: Attached .spine.json hashes do not match the live WASM-verified .mspb/.mpb certificate. Do not trust this prose overlay.'));
    }

    const metaRow = mk('div', 'spine-meta-row', '');
    metaRow.appendChild(mk('span', 'badge ' + rev.cls, rev.label));
    const m = spineObj.metrics || {};
    const isRev = m.readability_status === 'REVIEWABLE';
    metaRow.appendChild(mk('span', 'badge ' + (isRev ? 'badge-accept' : 'badge-warn'),
      (isRev ? 'REVIEWABLE' : 'OPAQUE') + ' (max segment ' + (m.max_unmilestoned_bytes || 0).toLocaleString() + ' B)'));
    metaRow.appendChild(mk('span', 'badge badge-neutral', (m.milestone_count || 0) + ' milestone(s)'));
    metaRow.appendChild(mk('span', 'badge badge-neutral', (m.idea_count || 0) + ' @idea note(s)'));
    wrap.appendChild(metaRow);

    if (rev.demoted_from === 'HUMAN_REVIEWED') {
      wrap.appendChild(mk('div', 'spine-alert',
        'Auto-demoted from HUMAN_REVIEWED because ' + (rev.mismatch_fields || []).join(', ') + ' changed since last approval.'));
    } else if (rev.state === 'HUMAN_REVIEWED' && rev.reviewer) {
      wrap.appendChild(mk('p', 'muted small',
        'Approved by ' + rev.reviewer + (rev.reviewed_at ? ' on ' + rev.reviewed_at : '') + (rev.note ? ' ("' + rev.note + '")' : '') + ' for this exact (spec, theorem, proof) hash triple.'));
    }

    if (Array.isArray(m.readability_reasons) && m.readability_reasons.length > 0) {
      const rList = mk('ul', 'spine-reasons', '');
      for (const reason of m.readability_reasons) rList.appendChild(mk('li', '', reason));
      wrap.appendChild(rList);
    }

    if (spineObj.idea) wrap.appendChild(mk('div', 'spine-idea-card', spineObj.idea));
    if (spineObj.statement) wrap.appendChild(mk('div', 'spine-stmt-box', spineObj.statement));

    // Semantic surface: definitions and axioms
    const surf = mk('div', 'spine-surface', '');
    const defBox = mk('div', 'spine-surface-box', '');
    defBox.appendChild(mk('div', 'spine-surface-title', 'Definitions Used'));
    if (Array.isArray(spineObj.definitions) && spineObj.definitions.length > 0) {
      const cl = mk('div', 'spine-chip-list', '');
      for (const d of spineObj.definitions) {
        const chip = mk('span', 'badge badge-neutral mono', d.name);
        if (d.idea) chip.title = d.idea;
        cl.appendChild(chip);
      }
      defBox.appendChild(cl);
    } else {
      defBox.appendChild(mk('span', 'muted small', 'None (primitive terms only)'));
    }
    surf.appendChild(defBox);

    const axBox = mk('div', 'spine-surface-box', '');
    axBox.appendChild(mk('div', 'spine-surface-title', 'Constitutional Root & Direct Axioms'));
    const axRow = mk('div', 'spine-chip-list', '');
    axRow.appendChild(mk('span', 'badge ' + trust.cls, trust.label));
    if (Array.isArray(spineObj.direct_axioms)) {
      for (const a of spineObj.direct_axioms) axRow.appendChild(mk('span', 'badge badge-neutral mono', a.name || a.hash.slice(0, 10)));
    }
    axBox.appendChild(axRow);
    surf.appendChild(axBox);
    wrap.appendChild(surf);

    // Collapsible milestone tree with Expand/Collapse all toggle
    const treeHead = mk('div', 'spine-tree-head', '');
    treeHead.appendChild(mk('strong', 'small', 'Compiled Milestone Chain'));
    const toggleAllBtn = mk('button', 'btn btn-sm', 'Expand all');
    toggleAllBtn.type = 'button';
    toggleAllBtn.setAttribute('aria-expanded', 'false');
    treeHead.appendChild(toggleAllBtn);
    wrap.appendChild(treeHead);

    const tree = mk('div', 'spine-tree', '');
    const totalOpBytes = spineObj.ops_bytes || r.byte_size || 0;
    if (Array.isArray(spineObj.milestones) && spineObj.milestones.length > 0) {
      for (const mn of spineObj.milestones) tree.appendChild(buildSpineNodeEl(mn, totalOpBytes));
    } else {
      tree.appendChild(mk('p', 'muted small', 'No milestone nodes recorded.'));
    }
    wrap.appendChild(tree);

    const syncToggle = () => {
      const items = tree.querySelectorAll('details.spine-node');
      const allOpen = items.length > 0 && Array.prototype.every.call(items, d => d.open);
      toggleAllBtn.setAttribute('aria-expanded', allOpen ? 'true' : 'false');
      toggleAllBtn.textContent = allOpen ? 'Collapse all' : 'Expand all';
    };
    toggleAllBtn.addEventListener('click', () => {
      const expand = toggleAllBtn.getAttribute('aria-expanded') !== 'true';
      for (const d of tree.querySelectorAll('details.spine-node')) d.open = expand;
      syncToggle();
    });
    tree.addEventListener('toggle', syncToggle, { capture: true });
    syncToggle();

    // Collapsed low-level raw proof details behind the live 52 KB WASM check
    const rawDet = mk('details', 'readable-details', '');
    rawDet.appendChild(mk('summary', 'readable-summary', 'Low-Level Verified Certificate Details (collapsed behind WASM check)'));
    const rawBody = mk('div', 'readable-body', '');
    rawBody.appendChild(mk('pre', 'receipt-mono', [
      'byte_size      : ' + r.byte_size.toLocaleString() + ' B (raw ' + (spineObj.raw_bytes || r.byte_size).toLocaleString() + ' B, ' + (spineObj.compression_pct || 0) + '% saved)',
      'step_gas_used  : ' + r.step_gas_used.toLocaleString(),
      'spec_hash      : ' + r.spec_hash,
      'theorem_hash   : ' + r.theorem_hash,
      'proof_hash     : ' + r.proof_hash,
      'direct_deps    : ' + (Array.isArray(spineObj.direct_deps) ? spineObj.direct_deps.length : r.dependency_hashes.length),
      'trans_axioms   : ' + (Array.isArray(spineObj.transitive_axioms) ? spineObj.transitive_axioms.length : r.axiom_hashes.length),
    ].join('\n')));
    rawDet.appendChild(rawBody);
    wrap.appendChild(rawDet);
    return wrap;
  }

  function showReceipt(container, title, r, entry, spineObj, lockObj) {
    container.hidden = false;
    container.textContent = '';
    const displayTitle = (entry && entry.title) ? entry.title : title;
    if (container === activeReceipt && proofDialogTitle) {
      proofDialogTitle.textContent = displayTitle;
    } else {
      container.className = 'inspector-box';
    }
    const hdr = mk('div', 'receipt-head', '');
    const badge = mk('span', 'badge ' + (r.verdict === 'ACCEPT' ? 'badge-accept' : 'badge-reject'),
      r.verdict === 'ACCEPT' ? 'WASM VERIFIED: ACCEPT' : 'WASM REJECT: ' + r.error_name);
    hdr.appendChild(badge);
    const trust = classifyTrust(r.axiom_hashes, entry);
    hdr.appendChild(mk('span', 'badge ' + trust.cls, trust.label));
    const rev = resolveReviewFromLock(r, spineObj, lockObj, entry);
    hdr.appendChild(mk('span', 'badge ' + rev.cls, rev.label));
    if (container !== activeReceipt) hdr.appendChild(mk('strong', '', '  ' + displayTitle));
    container.appendChild(hdr);

    // 4-tab Proof Inspector (Proof Spine | Human-Readable | MathLang Code | Cryptographic Receipt)
    const tablist = mk('div', 'inspector-tabs', '');
    tablist.setAttribute('role', 'tablist');
    tablist.setAttribute('aria-label', 'Proof view');

    const tabs = [
      { id: 'spine', label: 'Proof Spine' },
      { id: 'readable', label: 'Human-Readable Proof' },
      { id: 'code', label: 'MathLang Code' },
      { id: 'receipt', label: 'Cryptographic Receipt' },
    ];
    const defaultTab = spineObj ? 'spine' : 'readable';
    const panels = {};
    const tabBtns = {};

    const pSpine = mk('div', '', '');
    pSpine.setAttribute('role', 'tabpanel');
    pSpine.appendChild(buildSpinePanel(spineObj, r, trust, rev));
    panels.spine = pSpine;

    const pReadable = mk('div', '', '');
    pReadable.setAttribute('role', 'tabpanel');
    if (entry && entry.readable) {
      const rd = entry.readable;
      pReadable.appendChild(mk('div', 'readable-stmt', rd.statement));
      if (rd.summary) pReadable.appendChild(mk('p', 'readable-desc', rd.summary));
      if (Array.isArray(rd.steps) && rd.steps.length > 0) {
        const list = mk('ol', 'readable-steps', '');
        for (let i = 0; i < rd.steps.length; i++) {
          const st = rd.steps[i];
          const li = mk('li', 'readable-step', '');
          li.appendChild(mk('span', 'readable-idx', (i + 1) + '.'));
          li.appendChild(mk('span', 'readable-expr', st.expr));
          if (st.note) li.appendChild(mk('span', 'readable-note', st.note));
          list.appendChild(li);
        }
        pReadable.appendChild(list);
      }
    } else {
      if (entry && entry.description) pReadable.appendChild(mk('p', 'readable-desc', entry.description));
      pReadable.appendChild(mk('p', 'muted small',
        'Verified directly by the 52 KB zero-import WASM kernel (step_gas_used=' + r.step_gas_used.toLocaleString() +
        ', byte_size=' + r.byte_size.toLocaleString() + ' B). Switch to the MathLang Code or Cryptographic Receipt tabs to inspect the formal source and SHA-256 hashes.'));
    }
    pReadable.appendChild(mk('p', 'projection-note', 'The WASM kernel verifies only the canonical binary certificate (MSP1 + MPB1).'));
    panels.readable = pReadable;

    const pCode = mk('div', '', '');
    pCode.setAttribute('role', 'tabpanel');
    pCode.hidden = true;
    const srcText = (entry && entry.source_code)
      ? entry.source_code
      : '// Binary certificate verified directly in WASM.\n// Theorem: ' + displayTitle + '\n// theorem_hash: ' + r.theorem_hash;
    pCode.appendChild(mk('pre', 'inspector-code', srcText));
    if (entry && entry.source_code) {
      const act = mk('div', 'inspector-actions', '');
      const copyBtn = mk('button', 'btn btn-sm', 'Copy Code');
      copyBtn.type = 'button';
      copyBtn.addEventListener('click', async () => {
        try { await navigator.clipboard.writeText(srcText); copyBtn.textContent = 'Copied!'; setTimeout(() => { copyBtn.textContent = 'Copy Code'; }, 1500); } catch {}
      });
      const copyTexBtn = mk('button', 'btn btn-sm', 'Copy LaTeX');
      copyTexBtn.type = 'button';
      copyTexBtn.addEventListener('click', async () => {
        const tex = window.MathLangPlayground && typeof window.MathLangPlayground.toLatex === 'function'
          ? window.MathLangPlayground.toLatex(entry.readable ? (entry.readable.statement + '\n' + (entry.readable.steps || []).map(s => s.expr).join('\n')) : srcText)
          : srcText;
        try { await navigator.clipboard.writeText(tex); copyTexBtn.textContent = 'Copied LaTeX!'; setTimeout(() => { copyTexBtn.textContent = 'Copy LaTeX'; }, 1500); } catch {}
      });
      const labBtn = mk('button', 'btn btn-primary btn-sm', 'Open in Math Lab');
      labBtn.type = 'button';
      labBtn.addEventListener('click', () => {
        if (window.MathLangPlayground && typeof window.MathLangPlayground.loadSnippet === 'function') {
          window.MathLangPlayground.loadSnippet((entry.name || 'proof') + '.math', srcText);
        }
        if (proofDialog && proofDialog.open) proofDialog.close();
        window.location.hash = '#playground';
      });
      act.appendChild(copyBtn);
      act.appendChild(copyTexBtn);
      act.appendChild(labBtn);
      pCode.appendChild(act);
    }
    panels.code = pCode;

    const pReceipt = mk('div', '', '');
    pReceipt.setAttribute('role', 'tabpanel');
    pReceipt.hidden = true;
    const lines = [
      'verdict      : ' + r.verdict + ' (error_code=' + r.error_code + ', error_offset=' + r.error_offset + ')',
      'trust_tier   : ' + trust.label + (trust.unknown.length ? ' [unknown: ' + trust.unknown.join(', ') + ']' : ''),
      'spec_hash    : ' + r.spec_hash,
      'theorem_hash : ' + r.theorem_hash,
      'proof_hash   : ' + r.proof_hash,
      'direct_axioms: ' + r.axiom_hashes.length + ' | direct_deps: ' + r.dependency_hashes.length,
      'step_gas_used: ' + r.step_gas_used.toLocaleString() + ' | byte_size: ' + r.byte_size.toLocaleString() + ' B | elapsed: ' + r.elapsed_ms + ' ms',
    ];
    pReceipt.appendChild(mk('pre', 'receipt-mono', lines.join('\n')));
    panels.receipt = pReceipt;

    const selectTab = (key) => {
      for (const t of tabs) {
        const active = t.id === key;
        tabBtns[t.id].setAttribute('aria-selected', active ? 'true' : 'false');
        panels[t.id].hidden = active ? false : 'until-found';
        if (active) panels[t.id].setAttribute('tabindex', '0');
        else panels[t.id].removeAttribute('tabindex');
      }
    };
    for (const t of tabs) {
      const b = mk('button', 'inspector-tab', t.label);
      b.type = 'button';
      b.setAttribute('role', 'tab');
      b.setAttribute('aria-selected', t.id === defaultTab ? 'true' : 'false');
      b.addEventListener('click', () => selectTab(t.id));
      tabBtns[t.id] = b;
      panels[t.id].addEventListener('beforematch', () => selectTab(t.id));
      tablist.appendChild(b);
    }
    container.appendChild(tablist);
    container.appendChild(pSpine);
    container.appendChild(pReadable);
    container.appendChild(pCode);
    container.appendChild(pReceipt);
    selectTab(defaultTab);
  }

  async function verifyEntry(entry) {
    const reqs = [fetch('./' + entry.spec_file), fetch('./' + entry.proof_file)];
    if (entry.spine_file) reqs.push(fetch('./' + entry.spine_file));
    const res = await Promise.all(reqs);
    if (!res[0].ok || !res[1].ok) throw new Error('Failed to load bundle for ' + entry.name);
    const [spBuf, mpBuf] = await Promise.all([res[0].arrayBuffer(), res[1].arrayBuffer()]);
    let spineObj = null;
    if (res[2] && res[2].ok) {
      try { spineObj = await res[2].json(); } catch {}
    }
    const r = window.MathLangWasm.verifyBytes(new Uint8Array(spBuf), new Uint8Array(mpBuf));
    const ok = r.verdict === 'ACCEPT' && r.theorem_hash === entry.theorem_hash && r.proof_hash === entry.proof_hash;
    verifiedState.set(entry.id, { ok, receipt: r, spine: spineObj });
    renderGallery();
    renderLeaderboard();
    return { ok, receipt: r, spine: spineObj };
  }

  function renderFilters() {
    filterWrap.textContent = '';
    const domains = ['All', ...new Set(indexData.entries.map(e => e.domain))];
    for (const d of domains) {
      const b = mk('button', 'btn btn-sm' + (d === activeDomain ? ' btn-active' : ''), d);
      b.type = 'button';
      b.addEventListener('click', () => { activeDomain = d; renderFilters(); renderGallery(); });
      filterWrap.appendChild(b);
    }
  }

  function renderGallery() {
    galleryGrid.textContent = '';
    const rows = activeDomain === 'All' ? indexData.entries : indexData.entries.filter(e => e.domain === activeDomain);
    const groups = new Map();
    for (const e of rows) {
      if (!groups.has(e.domain)) groups.set(e.domain, []);
      groups.get(e.domain).push(e);
    }
    for (const [domain, items] of groups.entries()) {
      const sec = mk('div', 'domain-section', '');
      const hdr = mk('div', 'domain-header', '');
      hdr.appendChild(mk('h3', '', domain + ' (' + items.length + ')'));
      if (DOMAIN_INFO[domain]) hdr.appendChild(mk('p', '', DOMAIN_INFO[domain]));
      sec.appendChild(hdr);

      const grid = mk('div', 'gallery-grid', '');
      for (const e of items) {
        const card = mk('article', 'card');
        card.appendChild(mk('div', 'card-title', e.title || e.name));
        if (e.readable && e.readable.statement) card.appendChild(mk('div', 'card-stmt-box', e.readable.statement));
        if (e.description) card.appendChild(mk('div', 'card-meta', e.description));
        else if (e.readable && e.readable.summary) card.appendChild(mk('div', 'card-meta', e.readable.summary));
        card.appendChild(mk('div', 'card-meta mono', e.byte_size.toLocaleString() + ' B | gas ' + e.step_gas_used.toLocaleString() + (e.compression_pct > 0 ? ' | -' + e.compression_pct + '% DAG' : '')));
        if (e.review_state || e.readability_status) {
          const badges = mk('div', 'spine-meta-row', '');
          if (e.review_state === 'HUMAN_REVIEWED') badges.appendChild(mk('span', 'badge badge-accept', 'HUMAN-REVIEWED'));
          else if (e.review_state === 'EMPIRICAL') badges.appendChild(mk('span', 'badge badge-warn', 'EMPIRICAL'));
          else badges.appendChild(mk('span', 'badge badge-neutral', 'UNREAD'));
          if (e.readability_status === 'OPAQUE') badges.appendChild(mk('span', 'badge badge-warn', 'OPAQUE'));
          else if (e.readability_status === 'REVIEWABLE') badges.appendChild(mk('span', 'badge badge-accept', 'REVIEWABLE'));
          card.appendChild(badges);
        }
        const foot = mk('div', 'card-foot');
        const st = verifiedState.get(e.id);
        if (st) {
          foot.appendChild(mk('span', 'badge ' + (st.ok ? 'badge-accept' : 'badge-reject'),
            st.ok ? 'ACCEPT (' + st.receipt.elapsed_ms + ' ms)' : 'REJECT'));
          const tr = classifyTrust(st.receipt.axiom_hashes, e);
          foot.appendChild(mk('span', 'badge ' + tr.cls, tr.label));
        } else {
          foot.appendChild(mk('span', 'badge badge-neutral', 'Ready'));
        }
        const btn = mk('button', 'btn btn-sm btn-primary', 'Explore & Verify');
        btn.type = 'button';
        btn.disabled = !window.MathLangWasm.wasmReady;
        btn.addEventListener('click', async () => {
          btn.disabled = true;
          try {
            const out = await verifyEntry(e);
            showReceipt(activeReceipt, e.title || e.name, out.receipt, e, out.spine, null);
            if (proofDialog && !proofDialog.open) proofDialog.showModal();
          } catch (err) {
            activeReceipt.textContent = 'Error: ' + (err && err.message ? err.message : String(err));
            if (proofDialog && !proofDialog.open) proofDialog.showModal();
          } finally {
            btn.disabled = false;
          }
        });
        foot.appendChild(btn);
        card.appendChild(foot);
        grid.appendChild(card);
      }
      sec.appendChild(grid);
      galleryGrid.appendChild(sec);
    }
  }

  function renderLeaderboard() {
    lbBody.textContent = '';
    const sorted = [...indexData.entries].sort((a, b) => b.compression_pct - a.compression_pct || b.raw_bytes - a.raw_bytes);
    for (const e of sorted) {
      const tr = mk('tr');
      tr.appendChild(mk('th', '', e.name));
      tr.appendChild(mk('td', '', e.domain));
      tr.appendChild(mk('td', 'mono', e.byte_size.toLocaleString() + ' B'));
      tr.appendChild(mk('td', 'mono', e.raw_bytes.toLocaleString() + ' B'));
      tr.appendChild(mk('td', 'mono', e.compression_pct > 0 ? '-' + e.compression_pct + '%' : '0%'));
      tr.appendChild(mk('td', 'mono', e.step_gas_used.toLocaleString()));
      const st = verifiedState.get(e.id);
      const td = mk('td');
      td.appendChild(mk('span', 'badge ' + (st ? (st.ok ? 'badge-accept' : 'badge-reject') : 'badge-neutral'),
        st ? (st.ok ? 'ACCEPT' : 'REJECT') : 'Pending'));
      tr.appendChild(td);
      lbBody.appendChild(tr);
    }
  }

  async function handleFiles(fileList) {
    const files = Array.from(fileList || []);
    const specF = files.find(f => f.name.endsWith('.mspb'));
    const mpbF = files.find(f => f.name.endsWith('.mpb'));
    const spineF = files.find(f => f.name.endsWith('.spine.json'));
    const lockF = files.find(f => f.name === 'reviews.lock.json' || f.name.endsWith('.lock.json'));
    if (!specF || !mpbF) {
      dropResult.hidden = false;
      dropResult.textContent = 'Please provide both a .mspb spec file and a .mpb proof file (optional: .spine.json, reviews.lock.json).';
      return;
    }
    const labelParts = [specF.name, mpbF.name];
    if (spineF) labelParts.push(spineF.name);
    if (lockF) labelParts.push(lockF.name);
    dropLabel.textContent = 'Selected: ' + labelParts.join(' + ');
    try {
      const [sb, mb] = await Promise.all([specF.arrayBuffer(), mpbF.arrayBuffer()]);
      let spineObj = null;
      let lockObj = null;
      if (spineF) spineObj = JSON.parse(await spineF.text());
      if (lockF) lockObj = JSON.parse(await lockF.text());
      const r = window.MathLangWasm.verifyBytes(new Uint8Array(sb), new Uint8Array(mb));
      showReceipt(dropResult, mpbF.name, r, null, spineObj, lockObj);
    } catch (err) {
      dropResult.hidden = false;
      dropResult.textContent = 'Verification error: ' + (err && err.message ? err.message : String(err));
    }
  }

  dropzone.addEventListener('click', () => fileInput.click());
  dropzone.addEventListener('keydown', (e) => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fileInput.click(); } });
  fileInput.addEventListener('change', () => handleFiles(fileInput.files));
  dropzone.addEventListener('dragover', (e) => { e.preventDefault(); dropzone.classList.add('drag'); });
  dropzone.addEventListener('dragleave', () => dropzone.classList.remove('drag'));
  dropzone.addEventListener('drop', (e) => { e.preventDefault(); dropzone.classList.remove('drag'); handleFiles(e.dataTransfer.files); });

  btnVerifyPaste.addEventListener('click', () => {
    try {
      const sb = decodeBytes(pasteMspb.value);
      const mb = decodeBytes(pasteMpb.value);
      const r = window.MathLangWasm.verifyBytes(sb, mb);
      showReceipt(dropResult, 'pasted certificate', r);
    } catch (err) {
      dropResult.hidden = false;
      dropResult.textContent = 'Decode/verify error: ' + (err && err.message ? err.message : String(err));
    }
  });
  btnLoadSamplePaste.addEventListener('click', async () => {
    if (!indexData) return;
    const gn = indexData.entries.find(e => e.name === 'gnomon_identity') || indexData.entries[0];
    if (!gn) return;
    const [spRes, mpRes] = await Promise.all([fetch('./' + gn.spec_file), fetch('./' + gn.proof_file)]);
    const [sb, mb] = await Promise.all([spRes.arrayBuffer(), mpRes.arrayBuffer()]);
    pasteMspb.value = bytesToBase64(new Uint8Array(sb));
    pasteMpb.value = bytesToBase64(new Uint8Array(mb));
    dropResult.hidden = true;
  });
  btnClearPaste.addEventListener('click', () => {
    pasteMspb.value = '';
    pasteMpb.value = '';
    dropResult.hidden = true;
  });

  btnVerifyAll.addEventListener('click', async () => {
    btnVerifyAll.disabled = true;
    const t0 = performance.now();
    let ok = 0;
    for (const e of indexData.entries) {
      try { const res = await verifyEntry(e); if (res.ok) ok++; } catch {}
    }
    const ms = (performance.now() - t0).toFixed(1);
    batchSummary.textContent = ok + '/' + indexData.entries.length + ' WASM ACCEPT in ' + ms + ' ms';
    btnVerifyAll.disabled = false;
  });

  async function boot() {
    window.MathLangPlayground.init();
    const initialHash = (location.hash || '#verifier').slice(1);
    showView(initialHash, false);
    try {
      const [idxRes] = await Promise.all([fetch('./index.json', { cache: 'no-cache' }), window.MathLangWasm.init('./wasm/libmathv.wasm')]);
      if (!idxRes.ok) throw new Error('Could not load index.json');
      indexData = await idxRes.json();
      statusBadge.className = 'badge badge-accept';
      statusBadge.textContent = Math.round(window.MathLangWasm.wasmBytesLen / 1024) + ' KB WASM Ready';
      if (indexData.summary) {
        document.getElementById('stat-std').textContent = String(indexData.summary.std_theorems);
        const closed = indexData.summary.setmm_closed_proofs || indexData.summary.setmm_theorems;
        document.getElementById('stat-mm').textContent = Number(closed).toLocaleString();
        document.getElementById('stat-cm').textContent = String(indexData.summary.countermodels);
        document.getElementById('stat-wasm').textContent = Math.round(indexData.wasm_bytes / 1024) + ' KB';
      }
      renderFilters();
      renderGallery();
      renderLeaderboard();
      if (window.MathLangVisuals && typeof window.MathLangVisuals.init === 'function') {
        window.MathLangVisuals.init(indexData);
      }
      if (window.MathLangAudit && typeof window.MathLangAudit.init === 'function') {
        window.MathLangAudit.init(indexData);
      }
      btnVerifyAll.disabled = false;
      btnVerifyPaste.disabled = false;
      btnVerifyAll.textContent = 'Verify All ' + indexData.entries.length + ' Preloaded Proofs';
    } catch (err) {
      statusBadge.className = 'badge badge-reject';
      statusBadge.textContent = 'WASM load failed';
      activeReceipt.hidden = false;
      activeReceipt.textContent = 'WASM load failed: ' + (err && err.message ? err.message : String(err));
    }
  }

  boot();
})();

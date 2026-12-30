try {
  var m = document.querySelector('meta[name="color-scheme"]');
  var s = localStorage.getItem('color-scheme');
  if (m && (s === 'light' || s === 'dark')) m.content = s;
} catch (e) {}
